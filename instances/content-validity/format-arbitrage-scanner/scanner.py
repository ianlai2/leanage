#!/usr/bin/env python3
"""
Format-arbitrage scanner — platform-agnostic.

Works across Instagram, TikTok, YouTube, X, Facebook, Threads, Reddit,
Pinterest, LinkedIn, Snapchat, Twitch, or any custom platform label.
Platform metrics are normalized to common fields:

  audience_size : followers / subscribers / members / connections
  reach         : views / plays / impressions
                  (Reddit-style rows without views fall back to
                   upvotes + comments, flagged reach_is_proxy=true)
  engagements   : likes + comments + shares + saves (whatever is present)

Scoring is done WITHIN each platform first, then demand is normalized
per platform (log-reach z-score) so formats can be ranked ACROSS
platforms without raw view counts from bigger platforms dominating.

Input CSV/JSON columns (aliases accepted, case-insensitive):
  platform, format|niche|label, username|author|channel,
  followers|subscribers|audience|members|connections,
  views|plays|impressions|reach, upvotes, likes, comments, shares, saves,
  date|created_at|published_at, url

Usage:
  python3 scanner.py --sample
  python3 scanner.py export.csv --out report.md --csv scores.csv
  python3 scanner.py tiktok.csv youtube.json x.csv   # merge many exports
"""
import argparse, csv, json, math, os, statistics
from collections import defaultdict
from datetime import datetime

ALIASES = {
    "platform": ["platform", "source", "network"],
    "label": ["format", "niche", "label", "category", "topic"],
    "username": ["username", "author", "handle", "account", "channel", "creator"],
    "audience": ["followers", "follower_count", "subscribers", "subscriber_count",
                 "audience", "audience_size", "members", "connections", "fans"],
    "reach": ["views", "view_count", "plays", "play_count", "impressions", "reach"],
    "upvotes": ["upvotes", "score", "points"],
    "likes": ["likes", "like_count", "favorites", "hearts"],
    "comments": ["comments", "comment_count", "replies"],
    "shares": ["shares", "share_count", "reposts", "retweets"],
    "saves": ["saves", "save_count", "bookmarks", "pins"],
    "date": ["date", "created_at", "timestamp", "posted_at", "published_at"],
    "url": ["url", "permalink", "link"],
    "rpm": ["rpm", "revenue_per_mille", "est_rpm"],
}
# Platform payout priors (typical RPM, 2026 creator-reported ranges;
# planning estimates, not platform-published rates). Used only when a
# row carries no measured RPM, and flagged rpm_is_prior in results.
# Rank: YouTube long >> Facebook long > TikTok 1min+ >> Shorts/Reels/X;
# Instagram direct = $0 (client/brand money only).
PLATFORM_RPM_PRIORS = {
    "youtube": 4.0, "youtube_long": 4.0, "facebook": 3.0,
    "tiktok": 0.6, "youtube_shorts": 0.05, "instagram": 0.0,
    "x": 0.02, "snapchat": 0.03, "pinterest": 0.0, "reddit": 0.0,
    "linkedin": 0.0, "threads": 0.0,
}

PLATFORM_ALIASES = {
    "ig": "instagram", "insta": "instagram", "yt": "youtube", "youtube shorts": "youtube",
    "shorts": "youtube", "twitter": "x", "fb": "facebook", "li": "linkedin",
}

def norm_row(row):
    return {str(k).strip().lower().replace(" ", "_"): v for k, v in row.items()}

def pick(row, key):
    for a in ALIASES[key]:
        if a in row and row[a] not in (None, ""):
            return row[a]
    return None

def num(v, default=0.0):
    if v is None:
        return default
    s = str(v).strip().replace(",", "").replace("$", "")
    mult = 1
    if s and s[-1] in "KkMmBb":
        mult = {"k": 1e3, "m": 1e6, "b": 1e9}[s[-1].lower()]; s = s[:-1]
    try:
        return float(s) * mult
    except ValueError:
        return default

def parse_date(v):
    if not v:
        return None
    s = str(v).strip()
    for fmt in ("%Y-%m-%d", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S", "%Y/%m/%d"):
        try:
            return datetime.strptime(s[:19], fmt)
        except ValueError:
            pass
    try:
        return datetime.fromtimestamp(float(s))
    except ValueError:
        return None

def load(path):
    if path.endswith(".json"):
        data = json.load(open(path))
        if isinstance(data, dict):
            data = data.get("posts") or data.get("items") or data.get("data") or list(data.values())
        return data
    with open(path, newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))

def normalize(rows):
    posts = []
    for raw in rows:
        r = norm_row(raw)
        platform = str(pick(r, "platform") or "unknown").strip().lower()
        platform = PLATFORM_ALIASES.get(platform, platform)
        audience = num(pick(r, "audience"))
        reach = num(pick(r, "reach"))
        proxy = False
        if reach <= 0:  # Reddit-style: no views, use upvotes+comments as reach proxy
            reach = num(pick(r, "upvotes")) + num(pick(r, "comments"))
            proxy = reach > 0
        audience = max(audience, 0); reach = max(reach, 0)
        engagements = sum(max(num(pick(r, k)), 0) for k in ("likes", "comments", "shares", "saves"))
        posts.append({
            "platform": platform,
            "label": pick(r, "label") or "unlabeled",
            "username": pick(r, "username") or "?",
            "audience": audience, "reach": reach, "reach_is_proxy": proxy,
            "engagements": engagements,
            "outlier": reach / audience if audience > 0 else 0,
            "engagement_rate": engagements / reach if reach else 0,
            "date": parse_date(pick(r, "date")), "rpm": num(pick(r, "rpm")),
            "url": pick(r, "url") or "",
        })
    # dedupe: same URL, or same platform+creator+reach+date, counts once
    seen, deduped = set(), []
    for p in posts:
        key = ("url", p["url"]) if p["url"] else ("row", p["platform"], p["username"], p["reach"], str(p["date"]))
        if key in seen: continue
        seen.add(key); deduped.append(p)
    return deduped

def score(posts):
    # per-platform log-reach distribution for cross-platform demand normalization
    by_platform = defaultdict(list)
    for p in posts:
        by_platform[p["platform"]].append(math.log10(p["reach"] + 1))
    plat_stats = {}
    for plat, vals in by_platform.items():
        mu = statistics.mean(vals)
        sd = statistics.pstdev(vals) if len(vals) > 1 else 1.0
        plat_stats[plat] = (mu, sd or 1.0)

    groups = defaultdict(list)
    for p in posts:
        groups[(p["platform"], p["label"])].append(p)

    results = []
    for (platform, label), ps in groups.items():
        dates = [p["date"] for p in ps if p["date"]]
        weeks = max(((max(dates) - min(dates)).days / 7) if len(dates) > 1 else 1, 1/7) if dates else 1
        ppw = len(ps) / weeks
        med_reach = statistics.median(p["reach"] for p in ps)
        med_out = statistics.median(p["outlier"] for p in ps)
        breakouts = [p for p in ps if p["audience"] < 10_000 and p["outlier"] >= 10]
        mu, sd = plat_stats[platform]
        demand_z = (math.log10(med_reach + 1) - mu) / sd  # normalized demand
        # within-platform score (absolute) + cross-platform score (normalized demand)
        score_abs = math.log10(med_reach + 1) + math.log10(med_out + 1) \
            + (len(breakouts) / len(ps)) * 2 - math.log10(ppw + 1)
        score_x = 5 + demand_z * 1.5 + math.log10(med_out + 1) \
            + (len(breakouts) / len(ps)) * 2 - math.log10(ppw + 1)
        rpms = [p["rpm"] for p in ps if p["rpm"] > 0]
        med_rpm = statistics.median(rpms) if rpms else PLATFORM_RPM_PRIORS.get(platform, 0)
        rpm_is_prior = not rpms
        score_rev = score_x + (0.8 * math.log10(med_rpm + 1) if med_rpm else 0)
        top = max(ps, key=lambda p: p["outlier"])
        results.append({
            "platform": platform, "label": label, "posts": len(ps),
            "posts_per_week": round(ppw, 2), "median_reach": int(med_reach),
            "median_outlier_ratio": round(med_out, 2),
            "breakouts": len(breakouts), "breakout_rate": round(len(breakouts)/len(ps), 3),
            "confidence": "high" if len(ps) >= 10 else "medium" if len(ps) >= 4 else "low (small sample)",
            "demand_z": round(demand_z, 2),
            "score_within_platform": round(score_abs, 2),
            "score_cross_platform": round(score_x, 2),
            "window": "OPEN" if score_x >= 8 else "WATCH" if score_x >= 6.5 else "CROWDED/WEAK",
            "rpm": round(med_rpm, 2), "rpm_is_prior": rpm_is_prior,
            "revenue_per_100k_views": round(med_rpm * 100, 2) if med_rpm else None,
            "est_revenue_median_post": round(med_reach / 1000 * med_rpm, 2) if med_rpm else None,
            "score_revenue_adjusted": round(score_rev, 2),
            "reach_proxy": any(p["reach_is_proxy"] for p in ps),
            "top_outlier": f"@{top['username']} {int(top['reach']):,} reach / {int(top['audience']):,} audience ({top['outlier']:.0f}x) {top['url']}".strip(),
        })
    return sorted(results, key=lambda x: -x["score_revenue_adjusted"])

def transfer_candidates(results):
    """Formats scoring OPEN/WATCH on one platform with no/low presence on another."""
    platforms = sorted({r["platform"] for r in results})
    by_label = defaultdict(dict)
    for r in results:
        by_label[r["label"]][r["platform"]] = r
    out = []
    for label, per in by_label.items():
        best = max(per.values(), key=lambda r: r["score_cross_platform"])
        if best["window"] == "CROWDED/WEAK":
            continue
        missing = [p for p in platforms if p not in per]
        weak = [p for p, r in per.items() if r["window"] == "CROWDED/WEAK"]
        for target in missing + weak:
            out.append(f"- **{label}**: proven on {best['platform']} (score {best['score_cross_platform']}, {best['window']}) "
                       f"-> test on {target} ({'no data / low supply' if target in missing else 'currently weak there'})")
    return out

def render(results):
    lines = ["# Format-arbitrage scan (all platforms)", "",
             "Ranked by revenue-adjusted score (cross-platform score + 0.8*log10(RPM+1) when an rpm column is supplied).", "",
             "| Rank | Platform | Format / niche | Score X | Score rev-adj | RPM | $/100k views | Window | Posts | Posts/wk | Median reach | Median outlier | Breakouts |",
             "|---:|---|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|"]
    for i, r in enumerate(results, 1):
        lines.append(f"| {i} | {r['platform']} | {r['label']} | {r['score_cross_platform']} | {r['score_revenue_adjusted']} | {r['rpm'] or '-'} | {r['revenue_per_100k_views'] or '-'} | {r['window']} | {r['posts']} | {r['posts_per_week']} | {r['median_reach']:,} | {r['median_outlier_ratio']}x | {r['breakouts']} |")
    lines += ["", "## Top outlier per format/platform", ""]
    for r in results:
        lines.append(f"- **{r['platform']} / {r['label']}** — {r['top_outlier']}")
    transfers = transfer_candidates(results)
    if transfers:
        lines += ["", "## Platform-transfer candidates", "",
                  "Proven format on one platform, absent/weak on another — the cross-platform arbitrage:", ""] + transfers
    lines += ["", "_Breakout = audience under 10k with reach/audience >= 10. "
              "Cross-platform score normalizes demand within each platform (z-score of log median reach) "
              "so bigger platforms don't dominate. Reddit-style rows without views use upvotes+comments as a reach proxy._"]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Payout-weighted niche scoring + RPM triangulation (folded in 2026-12-15)
#
# score = 0.40*RPM + 0.20*Demand + 0.15*NonAdUpside + 0.10*LowSupply
#         + 0.10*Speed + 0.05*Safety          (components 1-10)
# ad_RPM = CPM x ads_per_view x 0.55 x geo x seasonality
# effective_RPM = ad_RPM + affiliate + leadgen + sponsor equivalents
# expected_mo = (views_mo/1000 x effective_RPM + nonad_mo) x success_prob
# success_prob = 0.25 + 0.05 * avg(LowSupply, Safety, Speed)
# ---------------------------------------------------------------------------

PAYOUT_WEIGHTS = {"rpm": .40, "demand": .20, "upside": .15,
                  "supply": .10, "speed": .10, "safety": .05}
BALANCED_WEIGHTS = {"rpm": .25, "demand": .20, "upside": .10,
                    "supply": .20, "speed": .10, "safety": .15}

def ads_per_view(minutes):
    return 0.45 if minutes < 8 else 0.60 if minutes <= 15 else 0.85

def estimate_rpm(cpm_lo, cpm_hi, minutes=12, geo=0.9, season=1.0):
    """Low/mid/high RPM triangulated from CPM benchmarks.
    Calibrated to published CPM->RPM ratios (insurance CPM $20-50 -> RPM $7-17)."""
    apv = ads_per_view(minutes)
    f = lambda cpm, mult, g, seas=1.0: cpm * apv * mult * 0.55 * g * seas
    return (round(f(cpm_lo, .65, 0.8), 2),
            round(f((cpm_lo + cpm_hi) / 2, 1.0, geo, season), 2),
            round(f(cpm_hi, 1.3, 1.0, 1.2), 2))

def effective_rpm(ad_rpm, commission=0, sales_per_1k=0, lead_value=0,
                  leads_per_1k=0, sponsor_fee=0, sponsor_views=0):
    total = ad_rpm + commission * sales_per_1k + lead_value * leads_per_1k
    if sponsor_fee and sponsor_views:
        total += sponsor_fee / sponsor_views * 1000
    return round(total, 2)

def rpm_score(eff_rpm):
    """Map effective RPM to 1-10 (log scale): $1->~2, $3->~4, $6->~6, $10->~8, $15+->10."""
    if eff_rpm <= 0:
        return 1
    return max(1, min(10, round(2 + 5.5 * math.log10(eff_rpm + 0.5), 1)))

# name, demand, upside, lowsupply, speed, safety, cpm_lo, cpm_hi, minutes,
# assumed_views_mo, nonad_mo, client_fee_mo (0 if ad-based), confidence
NICHE_PRESETS = [
 ("Tech/SaaS UGC (client-paid)",9,8,7,9,8,None,None,None,None,0,1200,"high"),
 ("Business software tutorials",8,9,7,7,8,10,30,10,80000,400,0,"medium"),
 ("Insurance / Medicare explainers",7,9,8,5,4,20,50,10,50000,300,0,"medium"),
 ("Estate / inheritance / probate",6,9,9,5,5,15,45,12,40000,250,0,"low-medium"),
 ("Senior care costs / assisted living",7,8,8,5,5,15,40,10,60000,200,0,"low-medium"),
 ("Government contracts for beginners",6,8,9,5,6,8,25,12,40000,300,0,"low"),
 ("Engineering / megaprojects",8,5,5,4,7,8,22,15,120000,100,0,"low-medium"),
 ("History documentary",9,5,4,4,7,6,18,20,200000,150,0,"medium"),
 ("Horror / dark psychology",9,6,4,5,5,3,12,25,250000,200,0,"low-medium"),
 ("Animals / wildlife",10,7,3,4,6,4,12,12,400000,300,0,"medium"),
]

def score_niches(weights=None, presets=None):
    w = weights or PAYOUT_WEIGHTS
    out = []
    for (name, demand, upside, supply, speed, safety,
         cpm_lo, cpm_hi, minutes, views_mo, nonad_mo, client_mo, conf) in (presets or NICHE_PRESETS):
        if cpm_lo is None:  # client-paid: fee is payout, RPM score by fee tier
            rpm_lo = rpm_mid = rpm_hi = eff = None
            r_score = 9
            gross = client_mo
        else:
            rpm_lo, rpm_mid, rpm_hi = estimate_rpm(cpm_lo, cpm_hi, minutes)
            eff = effective_rpm(rpm_mid, commission=0) + (nonad_mo / (views_mo / 1000) if views_mo else 0)
            eff = round(eff, 2)
            r_score = rpm_score(eff)
            gross = views_mo / 1000 * rpm_mid + nonad_mo
        score = (w["rpm"]*r_score + w["demand"]*demand + w["upside"]*upside
                 + w["supply"]*supply + w["speed"]*speed + w["safety"]*safety)
        p_success = round(0.25 + 0.05 * ((supply + safety + speed) / 3), 2)
        out.append({
            "niche": name, "score": round(score, 2), "rpm_score": r_score,
            "demand": demand, "upside": upside, "low_supply": supply,
            "speed": speed, "safety": safety,
            "rpm_low": rpm_lo, "rpm_mid": rpm_mid, "rpm_high": rpm_hi,
            "effective_rpm": eff, "confidence": conf,
            "assumed_views_mo": views_mo, "nonad_mo": nonad_mo,
            "gross_mo": round(gross), "success_prob": p_success,
            "expected_mo": round(gross * p_success),
            "views_for_1k": round(1000 / eff * 1000) if eff else None,
        })
    return sorted(out, key=lambda x: -x["score"])

def render_niches(rows, weights_name="Max payout"):
    lines = [f"# Niche scores ({weights_name} weights)", "",
             "Max payout: score = .40 RPM + .20 Demand + .15 Non-ad upside + .10 Low supply + .10 Speed + .05 Safety. "
             "RPM triangulated from CPM benchmarks (low/mid/high); effective RPM adds non-ad revenue per 1k views. "
             "Expected $/mo = gross x success probability. Assumptions editable; measured Studio RPM overrides estimates.", "",
             "| Rank | Niche | Score | RPM score | Eff. RPM | RPM low-mid-high | Expected $/mo | Gross $/mo | Views for $1k | Confidence |",
             "|---:|---|---:|---:|---:|---|---:|---:|---:|---|"]
    for i, r in enumerate(rows, 1):
        rpm_range = f"${r['rpm_low']}-{r['rpm_mid']}-{r['rpm_high']}" if r['rpm_mid'] else "client-paid"
        lines.append(f"| {i} | {r['niche']} | **{r['score']}** | {r['rpm_score']} | "
                     f"{('$'+str(r['effective_rpm'])) if r['effective_rpm'] else '-'} | {rpm_range} | "
                     f"${r['expected_mo']:,} | ${r['gross_mo']:,} | "
                     f"{format(r['views_for_1k'], ',') if r['views_for_1k'] else '-'} | {r['confidence']} |")
    return "\n".join(lines) + "\n"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("inputs", nargs="*", help="CSV/JSON exports, any platforms, merged")
    ap.add_argument("--sample", action="store_true")
    ap.add_argument("--out"); ap.add_argument("--csv")
    ap.add_argument("--topics", help="JSON file of candidate topics to score")
    ap.add_argument("--platforms", action="store_true", help="rank platforms for data search")
    ap.add_argument("--niches", action="store_true", help="score preset niches (payout weights)")
    ap.add_argument("--balanced", action="store_true", help="use balanced weights with --niches")
    ap.add_argument("--verify", action="store_true", help="append proof-verification section (Z3 verdicts + Lean artifact)")
    a = ap.parse_args()
    if a.topics:
        import json as _j
        print(render_topics(score_topics(_j.load(open(a.topics))["topics"])))
        return
    if a.platforms:
        print(render_platforms(platform_scores()))
        return
    if a.niches:
        w = BALANCED_WEIGHTS if a.balanced else PAYOUT_WEIGHTS
        rows = score_niches(w)
        report = render_niches(rows, "Balanced" if a.balanced else "Max payout")
        if a.verify:
            import verify as _verify
            lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "scanner-verification.lean")
            section, _ = _verify.verify(rows, lean_out=lean_path)
            report += section
        print(report)
        if a.out:
            open(a.out, "w").write(report)
        if a.csv:
            with open(a.csv, "w", newline="") as f:
                wr = csv.DictWriter(f, fieldnames=list(rows[0].keys())); wr.writeheader(); wr.writerows(rows)
        return
    paths = a.inputs
    if a.sample:
        paths = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "sample.csv")]
    if not paths:
        ap.error("give input file(s) or --sample")
    rows = []
    for path in paths:
        rows.extend(load(path))
    results = score(normalize(rows))
    report = render(results)
    print(report)
    if a.out:
        open(a.out, "w").write(report)
    if a.csv and results:
        with open(a.csv, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(results[0].keys())); w.writeheader(); w.writerows(results)


# ---------------------------------------------------------------------------
# Platform selection model (2026-12-15): which platforms to search, and how
# much of the data-search budget each gets. Payout-first, per Ian.
#
# platform_score = 0.50*payout + 0.20*evidence + 0.10*supply_gap
#                + 0.10*scalability + 0.05*access + 0.05*speed  (0-10)
# payout      = expected monthly payout ceiling for a strong operator
#               (ad RPM x realistic views, or client fees x capacity);
#               fee platforms are capped by hours, ad platforms scale.
# evidence    = observed posts on that platform: log median outlier +
#               breakout rate; neutral 5 when no observations yet.
# search_share = score^2 / sum(score^2): scan budget concentrates on top.
# Platforms below 10% share are signal/discovery only, not search targets.
# ---------------------------------------------------------------------------
PLATFORM_MODEL = [
    # platform, payout, supply_gap, scalability, access, speed, rpm_prior, note
    ("youtube_long", 9.5, 6, 10, 7, 5, 4.0, "55% ad share; $2-12 RPM, finance/B2B $15-25+; scales uncapped"),
    ("facebook_long", 7.5, 8, 8, 5, 5, 3.0, "In-stream $3-6 RPM; invite-only, older high-spend audience"),
    ("instagram", 7.0, 5, 4, 8, 9, 0.0, "$0 direct; UGC/brand fees $100-600+, capped by capacity"),
    ("tiktok", 6.5, 5, 7, 8, 8, 0.6, "$0.40-1.00/1k qualified 1min+; Shop + UGC fees"),
    ("linkedin", 6.5, 8, 4, 6, 6, 0.0, "$0 platform pay; B2B client budget, capped by capacity"),
    ("youtube_shorts", 3.0, 4, 9, 9, 9, 0.05, "$0.03-0.08 RPM; funnel into long-form only"),
    ("facebook_reels", 2.5, 6, 8, 6, 8, 0.1, "$0.02-0.20 RPM; repurpose only"),
    ("pinterest", 4.0, 7, 6, 8, 4, 0.0, "Search-intent affiliate; slow burn"),
    ("x", 3.5, 6, 6, 7, 8, 0.02, "No per-view rate; distribution for own products"),
    ("reddit", 2.0, 7, 5, 9, 6, 0.0, "Demand signal source, not a payout platform"),
]

def platform_scores(posts=None):
    """Rank platforms for data search; allocate search share by score^2."""
    import math as _m, statistics as _s
    evidence = {}
    if posts:
        from collections import defaultdict as _dd
        by = _dd(list)
        for p in posts:
            by[p["platform"]].append(p)
        for plat, ps in by.items():
            med_out = _s.median(p["outlier"] for p in ps)
            br = sum(1 for p in ps if p["audience"] < 10_000 and p["outlier"] >= 10) / len(ps)
            evidence[plat] = max(0, min(10, 2.5 * _m.log10(med_out + 1) + 3 * br))
    rows = []
    for plat, payout, gap, scale, access, speed, rpm, note in PLATFORM_MODEL:
        ev = evidence.get(plat, 5.0)
        score = (0.50 * payout + 0.20 * ev + 0.10 * gap
                 + 0.10 * scale + 0.05 * access + 0.05 * speed)
        rows.append({"platform": plat, "score": round(score, 2),
                     "payout": payout, "evidence": round(ev, 1),
                     "supply_gap": gap, "scalability": scale,
                     "access": access, "speed": speed,
                     "rpm_prior": rpm, "note": note,
                     "observed_posts": len([p for p in (posts or []) if p["platform"] == plat])})
    total = sum(r["score"] ** 2 for r in rows)
    for r in rows:
        r["search_share"] = round(r["score"] ** 2 / total, 3)
        r["tier"] = "search" if r["search_share"] >= 0.10 else "signal only"
    return sorted(rows, key=lambda x: -x["score"])

def render_platforms(rows):
    lines = ["# Platform selection model (payout-first)",
             "score = .50 payout + .20 evidence + .10 supply gap + .10 scalability "
             "+ .05 access + .05 speed; search share ∝ score²; <10% = signal only.", "",
             "| Rank | Platform | Score | Search share | Tier | Payout | Evidence | Gap | Scale | RPM prior | Note |",
             "|---:|---|---:|---:|---|---:|---:|---:|---:|---:|---|"]
    for i, r in enumerate(rows, 1):
        lines.append(f"| {i} | {r['platform']} | **{r['score']}** | {r['search_share']:.0%} | {r['tier']} | "
                     f"{r['payout']} | {r['evidence']} | {r['supply_gap']} | {r['scalability']} | "
                     f"{r['rpm_prior']} | {r['note']} |")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Topic scoring (2026-12-15): exact-topic selection within a format.
# topic_score = .30 demand + .25 story tension + .20 supply gap
#             + .15 RPM fit + .10 producibility        (components 1-10)
# Hard gates first: verifiable premise, real title number, no defamation
# risk, thumbnail <=4 words + one number. Gate fail = dead at any score.
# ---------------------------------------------------------------------------
TOPIC_WEIGHTS = {"demand": .30, "tension": .25, "supply_gap": .20,
                 "rpm_fit": .15, "producibility": .10}
TOPIC_GATES = ["verifiable_premise", "real_title_number",
               "no_defamation_risk", "thumbnail_works"]

def score_topics(topics):
    """topics: dicts with title, format, components, gates{gate: bool}."""
    out = []
    for t in topics:
        gates_ok = all(t.get("gates", {}).get(g, False) for g in TOPIC_GATES)
        score = sum(TOPIC_WEIGHTS[k] * t[k] for k in TOPIC_WEIGHTS)
        out.append({**t, "topic_score": round(score, 2) if gates_ok else None,
                    "gates_ok": gates_ok,
                    "failed_gates": [g for g in TOPIC_GATES
                                     if not t.get("gates", {}).get(g, False)]})
    return sorted(out, key=lambda x: -(x["topic_score"] or -1))

def render_topics(rows):
    lines = ["# Topic scores",
             "topic_score = .30 demand + .25 tension + .20 supply gap "
             "+ .15 RPM fit + .10 producibility; hard gates first.", "",
             "| Rank | Topic | Format | Score | Demand | Tension | Gap | RPM fit | Producible | Gates |",
             "|---:|---|---|---:|---:|---:|---:|---:|---:|---|"]
    for i, r in enumerate(rows, 1):
        lines.append(f"| {i} | {r['title']} | {r['format']} | "
                     f"{'**'+str(r['topic_score'])+'**' if r['gates_ok'] else 'DEAD'} | "
                     f"{r['demand']} | {r['tension']} | {r['supply_gap']} | "
                     f"{r['rpm_fit']} | {r['producibility']} | "
                     f"{'ok' if r['gates_ok'] else ','.join(r['failed_gates'])} |")
    return "\n".join(lines)

if __name__ == "__main__":
    main()
