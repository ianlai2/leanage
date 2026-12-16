# Content validity analysis — "Find ways to make AI watch videos" (ChatGPT share, 2026-12-15)

Question per idea: is it actually valid, and is it worth pursuing for Ian's
format-arbitrage / content work? Verdicts checked against vendor docs,
independent coverage, and local tests. No vidIQ used.

## Verdict table

| # | Idea / claim | Verdict | Worth pursuing? |
|---|---|---|---|
| 1 | AI "watching" requires frames (+audio), not link/transcript alone | **Valid** — core truth of the chat | Yes — design principle |
| 2 | GPT-6.3 Astra in ChatGPT Work/Codex analyzes uploaded MP4/WebM ≤512MB, frames+audio | **Valid** — OpenAI help confirms; paid plans, Work/Codex only, may inspect only parts, timestamps can err | Optional — file-upload route only, no link access |
| 3 | Google AI Studio/Gemini reads public YouTube links, frames+audio, free tier | **Valid** — Gemini docs: YouTube URLs in preview, public only, free tier 8h/day, 1fps sampling | **Yes — best free YouTube route** (needs free API key) |
| 4 | Claude can't take video; workaround = ffmpeg frames + transcript | **Valid** — uploads are docs/images; workaround loses native audio understanding | Fallback only; our clone does this better |
| 5 | Universal link access (YT/IG/X/Threads) with no site refusing | **Invalid as a guarantee** — chat itself admits IG/X/Threads blocked automation; only Chrome session worked | Build router with honest partial reports, not universal promise |
| 6 | Obscura cloud sandbox as anti-refusal fallback | **Partially valid** — real OSS stealth headless browser (Rust, CDP, fingerprint randomization); hosted cloud is waitlist/per-order, media playback may differ from Chromium | Deprioritize — ToS/anti-bot risk, unproven for IG video |
| 7 | Agent Reach multi-platform agent access | **Partially valid** — real OSS CLI, multi-backend; several channels need cookies/proxy | Optional glue, not core |
| 8 | vidIQ Video Watch / Reel analysis: free 150 credits, short-form 10, long-form 25, research 5; scene-by-scene + Five Forces | **Valid** — vidIQ help + independent reviews confirm pricing/features; arbitrary X/Threads links not covered | Skip per instruction — cloned instead (below) |
| 9 | Muse can do same via vidIQ connector; Muse alone unverified | **Outdated** — local test: Instagram connector media-understanding returned narrative summary + full on-screen text + speech content for a saved Reel, no vidIQ | **Yes — already have it for IG**; audio nuance (music/tone) unproven |
| 10 | Codex main agent for mixed links, Muse alt for IG/Threads | **Reasonable judgment**, not a fact | Moot — Muse + clone + Gemini covers it |
| 11 | Deciding test: timestamped visual detail + sound cue absent from caption | **Valid methodology** | Yes — adopt as acceptance test for any route |
| 12 | Reusable skill workflow built in that chat | **Unverified** — cloud sandbox never run; probes mostly failed; honestly disclosed | Rebuild our own (done, prototype) |

## Built & tested: Video Watch clone (no vidIQ)
`video_watch.py` — ffprobe metadata, scene-cut detection (ffmpeg scene
filter + PIL frame-diff; the luma filter alone missed color-only cuts,
frame-diff fixed it), hook-window frames (0.5/1.5/3s) + per-scene frames,
audio loudness/silence-gap analysis, retention flags, OCR hook
(tesseract not installed), transcript hook (whisper not installed).
Tested on synthetic 12s 3-scene video: correctly found cuts at 4.0/8.0s,
10 cuts/min, loudness -21.79 LUFS. Semantic scene-by-scene read = frames
handed to vision model (Muse). Deterministic half + judgment half is
exactly how vidIQ's tool is structured.

## What the clone still lacks vs vidIQ
- Proprietary keyword/outlier/channel dataset (replace with scanner data)
- Built-in transcript (add whisper.cpp/faster-whisper — local, free)
- OCR (add tesseract — free)
- Link ingestion per platform (YouTube: Gemini API or yt-dlp captions;
  Instagram: connector media-understanding; X/Threads: browser session)

## Pursue / skip
**Pursue:** (1) clone integrated into scanner for format-feature extraction,
(2) Gemini free API key route for YouTube links, (3) IG media-understanding
batching over saves (light, rate-limit aware), (4) link router that marks
partial coverage honestly.
**Skip/deprioritize:** vidIQ subscription, Obscura stealth scraping as a
primary route, universal-access promises, Claude frames-only workaround.

## Sources
- OpenAI Video Understanding help: https://help.openai.com/en/articles/20001708-analyze-uploaded-videos-with-video-understanding
- Gemini video understanding docs (YouTube URLs preview, 8h/day free): https://aistudio.google.com/docs/video-understanding?hl=id
- vidIQ credits help: http://support.vidiq.com/en/articles/13928456-features-credits-by-plan
- vidIQ for Instagram (Five Forces): https://vidiq.com/blog/post/vidiq-for-instagram/
- Obscura / Agent Reach overview: https://321.market/en/blogs/5-4p6gx5/
- Local tests: instagram-cli media-understanding on saved Reel 2026-12-15; video_watch.py synthetic test
