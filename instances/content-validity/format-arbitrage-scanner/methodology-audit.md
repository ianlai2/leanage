# Scanner methodology & architecture audit (2026-12-15)

## Architecture (verified as process)
ingest (CSV/JSON/agent/manual) -> normalize (aliases, platform labels,
audience/reach/engagements, proxy flag) -> score (within-platform,
cross-platform demand z, revenue-adjusted; niche payout model) ->
verify (Z3 + Lean, `verify.py`) -> report/Space.
Process model `architecture_process.json`: PROCESS VERIFIED
(all states reachable, no deadlocks, report only after verify,
empirical inputs tagged throughout).
Space layer: daily scan agent + import/manual adds; not a live API
firehose (IG/TikTok expose no public post-search API) — data quality
is bounded by what the agent/imports actually observe.

## Methodology: what is sound
- Outlier ratio (reach/audience) + breakout definition (<10k, >=10x):
  correct directional signal for format arbitrage; median-based, so
  one viral post does not move a format's median much at n>=4.
- Within-platform scoring before cross-platform demand z-normalization
  (log reach): prevents big-platform raw views dominating. Direction
  formally proved (score up with outlier/demand, down with supply).
- Payout-weighted niche score: convex combination, bounded [1,10],
  weights sum to 1 — proved in Lean. RPM triangulation formula
  monotonic in CPM — proved. Expected payout <= gross — proved.
- Revenue adjustment is log-scaled, so RPM cannot swamp demand.

## Methodology: assumptions, not facts (tagged, editable)
- Window thresholds (OPEN >=8, WATCH >=6.5), score coefficients
  (1.5 demand-z, 2.0 breakout-rate, 0.8 RPM), success-probability
  formula, ads-per-view steps (0.45/0.60/0.85, discontinuous at
  8 and 15 min), niche component scores and CPM/view assumptions:
  judgment inputs. Proof covers arithmetic, not calibration.
  No backtest against realized channel revenue exists yet.
- Posts/week uses observed date span, not observation window:
  same-day batches inflate supply (7 posts one day -> 49/wk).
  Treat supply as rough unless imports cover a known window.

## Refuted claims (countermodels in methodology_claims.json)
- "No data on platform X => low supply": NOT ENTAILED. Absence of
  observations is not evidence of absence; transfer candidates are
  hypotheses to test, not verified windows.
- "One breakout post => reliably OPEN": NOT ENTAILED. n=1 gives
  breakout_rate 1.0 and +2 score; future rate can collapse.
  Mitigation shipped: confidence field (low <4 posts).
- "Missing RPM is ranking-neutral": NOT ENTAILED. Missing RPM gets
  no revenue bonus, so unknown-RPM formats rank below known-RPM
  peers at equal demand. Acceptable if read as "unproven revenue".

## Bugs found and fixed in this audit
1. Audience 0 => outlier = reach (50,000x fake breakout). Fixed:
   outlier 0 when audience unknown/zero.
2. Duplicate rows counted multiple times. Fixed: dedupe by URL or
   platform+creator+reach+date.
3. Negative metrics accepted; "$5" parsed as 0. Fixed: clamp >=0,
   strip $.
4. No sample-size confidence. Added confidence field.

## Residual risks / next verification steps
- Calibrate thresholds/coefficients against outcomes (backtest:
  did OPEN formats actually produce outlier posts 30-60 days later?)
- Demand z uses the group itself in platform stats (small-platform
  self-influence); leave-one-out would be cleaner at small n.
- Engagement rate computed but unused in scoring; either use it as
  a quality gate or drop it.
- Label matching for transfers is exact-string; synonyms split formats.
