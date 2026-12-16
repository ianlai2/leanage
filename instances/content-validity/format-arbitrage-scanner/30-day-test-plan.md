# 30-Day Test: AI/Tech Stories + What-If (YouTube Long-Form)

Built 2026-12-15 from scanner board evidence. Decision rule: OPEN window
(score_cross >= 8) + real observations + payout-weighted fit. Kill criteria
pre-registered below; no moving goalposts mid-test.

## Why these two formats
- AI/tech company stories: 1.83M views / 10.5k subs = 175x outlier
  (Rough Cut Pete), ~$8 benchmark RPM, 8 breakout channels, 16.5x median
  outlier (Returbe Oct 5-Dec 4 2026). Highest RPM narration format; fits
  Ian's existing AI research saves.
- What-if / hour-by-hour: 720k / 2,160 subs = 333x (The Scale Room),
  531k / 6,920 = 77x (Dummyology), ~$6.50 benchmark RPM, 7 breakouts.
- Same production pipeline for both: research script -> narration ->
  charts/maps/timelines -> thumbnail. Faceless, original analysis
  (YouTube reused-content policy: research scripts, not AI voice over stock).

## Cadence
12 videos / 30 days = 3 per week (Mon/Wed/Fri). 8 AI/tech stories,
4 what-if. 10-15 min each (mid-roll eligible, ads_per_view 0.60-0.85).
Batch: research+scripts week 0, record/edit in pairs.

## The slate (title = format template, verify facts before scripting)
AI/tech stories (rise & fall / rebuild / charged-him template):
1. Adobe Charged Him to Cancel. So He Rebuilt Adobe. (proven template;
   do a different company: e.g. "Figma Charged $X. So He Rebuilt Figma.")
2. The $1B AI Startup With 12 Employees (what happened to the team-size story)
3. He Sold His AI Company for $X. Then Bought It Back for $Y.
4. The App That Killed Its Own Company (pricing change -> exodus -> rebuild)
5. OpenAI's $X Bet Nobody Noticed (one decision, hour-by-hour consequences)
6. The Founder Who Automated Himself Out of a Job
7. Why Every AI Tool Is Becoming the Same Tool (consolidation story)
8. The $0 Marketing Strategy Behind [tool] (distribution story)

What-if / hour-by-hour:
9.  Hour by Hour: What If the Internet Went Down for 24 Hours?
10. Hour by Hour: What If GPS Stopped Working Tomorrow?
11. What If AI Models Stopped Improving Today? (Year 1 / Year 5 / Year 10)
12. Hour by Hour: The Day the Power Grid Fails

Each title must pass validity check before production: factual premise
sourced, numbers verified, no invented revenue claims (proof-verifier
claim check for any numeric claim in title/thumbnail).

## Production pipeline (per video, target <= 6 hrs)
1. Research: 3+ primary sources, claim list with sources (1.5h)
2. Script: hook in first 30s (stakes + number), open loops every ~2 min,
   payoff structure mirror of breakout examples (1.5h)
3. Visuals: charts, timelines, maps, screen captures; no stock-voice slop (1.5h)
4. Narration + edit + captions (1h)
5. Thumbnail: 3 variants, one number, one face/object, <=4 words (0.5h)
Local abliterated model = bulk draft/research worker only; frontier model
or human = fact QA. Nothing publishes with unverified numbers.

## Metrics (check at 48h, 7d, 30d per video)
- Outlier ratio vs channel median (views / median views; new channel:
  views / subs once subs > 100)
- CTR (target >= 5% browse), AVD % (target >= 45% at 12 min)
- RPM once monetized; before YPP, track views only
- Subs per 1k views (target >= 3)

## Kill / scale criteria (pre-registered)
- After 6 videos: if NO video clears 10x channel baseline AND median
  views < 5k -> format failing for this execution; pivot slate to
  history/war narration (18 breakouts, $5.50 RPM) or stop.
- After 12 videos: median outlier < 3x -> kill. Median >= 3x or any
  video >= 50k views -> scale to 4-5/week, double down on winning format
  (whichever of the two has higher median outlier).
- Any video >= 250k views -> immediate follow-up within 72h (sequel/
  adjacent company), regardless of schedule.

## Expected payout scenarios (assumptions, not promises)
At $8 RPM (AI/tech) / $6.50 (what-if), blended ~$7.50:
- Weak: 12 x 5k views = 60k -> ~$450/mo run-rate once monetized
- Base: 12 x 40k = 480k -> ~$3,600
- Breakout: 1 x 500k + 11 x 40k = 940k -> ~$7,050
Pre-YPP (1k subs + 4k watch hours) revenue = $0; test buys evidence.
Parallel cash track unchanged: Tech/SaaS UGC outreach (score 8.60).

## Backtest hook
Record predictions now (median outlier, views) vs outcomes at day 30;
feeds scanner threshold calibration (OPEN >= 8 validity).

## Topic selection (implemented 2026-12-15)
topic_score = .30 demand + .25 story tension + .20 supply gap
            + .15 RPM fit + .10 producibility   (components 1-10)
Hard gates first: verifiable premise, real title number, no defamation
risk, thumbnail <=4 words + one number. Gate fail = dead at any score.
Candidates: topic-candidates.json (32: original slate 12 + 20 fresh;
component scores are judgment estimates pending calibration vs outcomes).
Run: python3 scanner.py --topics topic-candidates.json
Title pre-test: 5 titles per surviving topic; number/name/reversal or kill.
Sequence: lead with highest topic_score, alternate formats, sequel
breakout subjects within 72h, drop subjects that flop twice.
Record topic_score vs actual outlier/CTR/AVD per video to calibrate.

Top scored (2026-12-15): He Automated His Job and Got Promoted 8.45;
He Cloned Himself With AI 8.20; $20/Month Tool vs $200K Employee 8.15;
Hour by Hour: Money Stops Working 8.10; Startup That Fired Everyone 8.05.
Original slate topics rank 11-32 against fresh candidates — slate should
be re-picked from the ranked list before production, gates verified per topic.
