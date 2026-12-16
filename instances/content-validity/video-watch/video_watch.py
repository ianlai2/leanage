#!/usr/bin/env python3
"""
Video Watch clone (no vidIQ): analyze a local video file the way vidIQ's
short-form/long-form watch tools claim to — scene-by-scene structure,
hook window, pacing, on-screen text (OCR if tesseract present),
audio profile, and a retention-risk critique scaffold.

Pipeline: ffprobe metadata -> ffmpeg scene-cut detection -> frame
extraction (hook frames + per-scene) -> contact sheet -> audio stats
(loudness, silence gaps) -> optional OCR/transcript hooks -> report.

The frames + transcript are then handed to a vision model (Muse) for
the semantic scene-by-scene read. This script does the deterministic
half; the model does the judgment half. That split is the clone.

Usage: python3 video_watch.py video.mp4 [--out report.md]
"""
import argparse, json, os, re, subprocess, sys

def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)

def probe(path):
    r = run(["ffprobe","-v","quiet","-print_format","json","-show_format","-show_streams",path])
    return json.loads(r.stdout)

def scene_cuts(path, threshold=0.25):
    """Two detectors merged: ffmpeg scene filter (luma) + PIL frame-diff
    on 2fps thumbnails (catches color-only cuts the luma filter misses)."""
    r = run(["ffmpeg","-i",path,"-filter:v",f"select='gt(scene,{threshold})',showinfo",
             "-f","null","-"])
    times = [float(m) for m in re.findall(r"pts_time:([0-9.]+)", r.stderr)]
    try:
        from PIL import Image
        import io
        r2 = run(["ffmpeg","-i",path,"-vf","fps=2,scale=64:64","-f","image2pipe",
                  "-vcodec","mjpeg","-"])
        # split jpeg stream
        data, frames, start = r2.stdout.encode('latin1') if isinstance(r2.stdout,str) else b'', [], None
    except Exception:
        pass
    # frame-diff via temp thumbnails (simpler + robust)
    import tempfile, glob
    try:
        from PIL import Image
        with tempfile.TemporaryDirectory() as td:
            run(["ffmpeg","-y","-v","error","-i",path,"-vf","fps=2,scale=64:64",
                 os.path.join(td,"t_%04d.jpg")])
            files = sorted(glob.glob(os.path.join(td,"t_*.jpg")))
            prev = None
            for i,f in enumerate(files):
                px = list(Image.open(f).convert("RGB").resize((16,16)).getdata())
                if prev is not None:
                    diff = sum(abs(a[c]-b[c]) for a,b in zip(px,prev) for c in range(3)) / (len(px)*3*255)
                    if diff > 0.18:
                        times.append(i/2)
                prev = px
    except Exception:
        pass
    # dedupe near-identical timestamps
    out=[]
    for t in sorted(set(round(t,2) for t in times if t > 0.1)):
        if not out or t-out[-1] > 0.6: out.append(t)
    return out

def extract_frame(path, t, out):
    run(["ffmpeg","-y","-ss",str(t),"-i",path,"-frames:v","1","-q:v","3",out])
    return os.path.exists(out)

def audio_stats(path):
    r = run(["ffmpeg","-i",path,"-af","loudnorm=print_format=json","-f","null","-"])
    m = re.search(r"\{[^{}]*\"input_i\"[^{}]*\}", r.stderr, re.S)
    loud = json.loads(m.group(0)) if m else {}
    r2 = run(["ffmpeg","-i",path,"-af","silencedetect=noise=-35dB:d=0.6","-f","null","-"])
    silences = re.findall(r"silence_start: ([0-9.]+).*?silence_end: ([0-9.]+)", r2.stderr, re.S)
    return loud, [(float(a),float(b)) for a,b in silences]

def ocr(path):
    if run(["which","tesseract"]).returncode != 0:
        return None
    r = run(["tesseract",path,"stdout","--psm","6"])
    return r.stdout.strip()

def analyze(path, outdir):
    os.makedirs(outdir, exist_ok=True)
    meta = probe(path)
    dur = float(meta["format"]["duration"])
    vstream = next((s for s in meta["streams"] if s["codec_type"]=="video"), {})
    astream = next((s for s in meta["streams"] if s["codec_type"]=="audio"), None)
    cuts = scene_cuts(path)
    scenes = [0.0] + cuts + [dur]
    # frames: hook window (0.5s, 1.5s, 3s) + mid-scene frames
    frame_times = sorted(set([min(0.5,dur/2), min(1.5,dur*0.9), min(3.0,dur*0.95)] +
                             [(scenes[i]+scenes[i+1])/2 for i in range(len(scenes)-1)]))
    frames = []
    for i,t in enumerate(frame_times):
        fp = os.path.join(outdir, f"frame_{i:02d}_{t:.1f}s.jpg")
        if extract_frame(path, t, fp):
            frames.append({"t": round(t,2), "file": fp, "ocr": ocr(fp)})
    loud, silences = audio_stats(path) if astream else ({}, [])
    cuts_per_min = len(cuts) / (dur/60) if dur else 0
    report = {
        "file": path, "duration_s": round(dur,2),
        "resolution": f"{vstream.get('width')}x{vstream.get('height')}",
        "has_audio": bool(astream),
        "scene_cuts_s": cuts, "scene_count": len(scenes)-1,
        "cuts_per_min": round(cuts_per_min,1),
        "hook_window": {"first_cut_s": cuts[0] if cuts else None,
                        "frames_in_first_3s": [f["t"] for f in frames if f["t"]<=3.0]},
        "frames": frames,
        "audio": {"integrated_lufs": loud.get("input_i"), "true_peak": loud.get("input_tp"),
                  "silence_gaps": silences},
        "retention_flags": [],
    }
    if not cuts or cuts[0] > 4:
        report["retention_flags"].append("No visual change in first 4s: hook relies entirely on subject/text.")
    if cuts_per_min < 6 and dur > 20:
        report["retention_flags"].append("Low cut rate for length: pacing/drop-off risk in mid-section.")
    if silences:
        report["retention_flags"].append(f"{len(silences)} silence gap(s) >0.6s: dead-air drop-off points.")
    if not astream:
        report["retention_flags"].append("No audio track: analysis is visual-only.")
    return report

def render(r):
    lines = [f"# Video Watch report: {os.path.basename(r['file'])}","",
             f"- Duration {r['duration_s']}s, {r['resolution']}, audio: {r['has_audio']}",
             f"- Scenes: {r['scene_count']} (cuts at {r['scene_cuts_s']}), {r['cuts_per_min']} cuts/min",
             f"- Hook: first cut at {r['hook_window']['first_cut_s']}s",
             f"- Audio loudness: {r['audio']['integrated_lufs']} LUFS, silence gaps: {r['audio']['silence_gaps']}","",
             "## Frames for vision-model read",""]
    for f in r["frames"]:
        lines.append(f"- {f['t']}s — {f['file']}" + (f" — OCR: {f['ocr'][:120]}" if f.get("ocr") else ""))
    lines += ["","## Retention flags",""] + [f"- {x}" for x in r["retention_flags"]] or ["- none"]
    lines += ["","_Semantic scene-by-scene read: hand frames + transcript to the vision model. "
              "Transcript hook: whisper.cpp / faster-whisper if installed; Instagram stored "
              "media-understanding covers Reels speech + on-screen text without downloading._"]
    return "\n".join(lines)+"\n"

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("video"); ap.add_argument("--out")
    ap.add_argument("--frames-dir", default="frames")
    a = ap.parse_args()
    rep = analyze(a.video, a.frames_dir)
    text = render(rep); print(text)
    if a.out: open(a.out,"w").write(text)
    json.dump(rep, open(os.path.join(a.frames_dir,"report.json"),"w"), indent=1, default=str)
