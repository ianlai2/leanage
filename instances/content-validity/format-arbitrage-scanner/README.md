# Format-Arbitrage Scanner (all platforms)

Scores content formats/niches by demand vs supply across **any** social
platform — Instagram, TikTok, YouTube, X, Facebook, Threads, Reddit,
Pinterest, LinkedIn, Snapchat, Twitch, or custom labels — following the
Victor Guo / Angus Sewell framework: small accounts getting disproportionate
reach signal a format with high demand and low supply.

## Quick start
    python3 scanner.py --sample
    python3 scanner.py tiktok.csv youtube.json instagram.csv --out report.md --csv scores.csv

Merge as many exports as you like; each row just needs a `platform` value.

## Input format
CSV or JSON, flexible column aliases (case-insensitive):
- `platform` — instagram / tiktok / youtube / x / facebook / threads / reddit / ...
- `format` (or niche/label) — your format label; this is the unit scored
- `username` (or author/channel), `url`, `date`
- audience: `followers` / `subscribers` / `members` / `connections`
- reach: `views` / `plays` / `impressions` (Reddit rows without views fall
  back to `upvotes` + `comments` as a flagged reach proxy)
- engagements: `likes`, `comments`, `shares`/`reposts`, `saves`/`pins`

Data sources: Apify actors (TikTok/Instagram/YouTube/X/Facebook), platform
analytics exports, or manual tracking. Label formats consistently
("ranking list", "$1 vs $X", "story in car", "screen-record workflow").
Scan small accounts (<10k audience) in adjacent niches/platforms weekly;
windows close fast.

## Metrics
- **Outlier ratio** = reach / audience. >=10x under 10k audience = breakout.
- **Demand** = median reach. **Supply** = posts/week.
- **Within-platform score** uses absolute demand.
- **Cross-platform score** normalizes demand per platform (z-score of log
  median reach) so YouTube/TikTok raw views don't crush X/Reddit/Threads.
  >=8 OPEN, >=6.5 WATCH, else CROWDED/WEAK.
- **Platform-transfer candidates**: formats proven OPEN/WATCH on one
  platform but absent/weak on another — the cross-platform arbitrage.

## Scoring algorithm (folded in 2026-12-15)

One algorithm, three layers:

**1. Niche score (payout-weighted, default)**
`score = .40 RPM + .20 Demand + .15 Non-ad upside + .10 Low supply + .10 Speed + .05 Safety`
Components 1-10. `--balanced` switches to the earlier balanced preset.

**2. RPM triangulation** (feeds the RPM component)
`ad_RPM = CPM x ads_per_view x 0.55 creator share x geo x seasonality`
ads/view mid-case: 0.45 (<8min), 0.60 (8-15min), 0.85 (20min+); low x0.65, high x1.3.
Calibrated to published CPM->RPM ratios (insurance CPM $20-50 -> RPM $7-17).
`effective_RPM = ad_RPM + affiliate + lead-gen + sponsor equivalents` (non-ad $ per 1k views).
Client-paid niches (SaaS UGC) use fee/video as payout directly.
RPM score maps effective RPM log-scale to 1-10 (~$3->4, $6->6, $10->8, $15+->10).

**3. Expected payout**
`gross_mo = views_mo/1000 x ad_RPM + nonad_mo` (or videos x fee);
`success_prob = 0.25 + 0.05 x avg(LowSupply, Safety, Speed)`;
`expected_mo = gross_mo x success_prob`. Also reports views needed for $1k.

Run it: `python3 scanner.py --niches` (add `--balanced`, `--out`, `--csv`).
Post-level format scoring (outlier/breakout/supply, cross-platform normalized,
revenue-adjusted) runs on imported exports as before. Measured YouTube Studio
RPM overrides estimates once available.

## Proof verification
`python3 scanner.py --niches --verify` appends a machine-checked section:
weight normalization, score boundedness, RPM monotonicity, success-probability
bounds, expected-payout identity, and per-niche score arithmetic — Z3 verdicts
plus `scanner-verification.lean` for Lean checking (proof-verifier project).
Empirical inputs (CPM benchmarks, component scores) remain assumptions.
Scanner changes follow the verification loop: prove -> hunt bugs ->
fix -> reprove -> gate (`~/workspace/proof-verifier/verify_loop.py`).
No scanner change is "done" until the loop passes.
