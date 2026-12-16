#!/usr/bin/env python3
"""
RPM estimator — derive approximate RPM from observable stats.

YouTube publishes no official niche RPM, so estimate it three ways and
triangulate:

1) Ad-math:  RPM = CPM x impressions_per_view x monetized_playback_rate
                    x creator_share x geo_multiplier x seasonality
   - CPM: what advertisers pay per 1,000 ad impressions (published
     benchmark ranges exist per niche, e.g. vidIQ).
   - ads_per_view (= impressions_per_view x monetized_playback_rate):
     calibrated so CPM->RPM ratios match published benchmarks
     (e.g. insurance CPM $20-50 -> RPM $7-17 is a ~0.34 ratio).
     Mid-case ads/view: ~0.45 for <8min (no mid-rolls), ~0.60 for
     8-15min, ~0.85 for 20min+ with mid-rolls. Low case x0.65,
     high case x1.3 (ad blockers, limited ads, region move this).
   - creator_share: 0.55 YouTube long-form.
   - geo_multiplier: US=1.0, UK/CA/AU ~0.75, DE/FR/NL ~0.55,
     LatAm ~0.25, IN/PH/ID ~0.12 (rough planning factors).
   - seasonality: Q4 ~1.2-1.4, Q1 ~0.75-0.9, else 1.0.
     Insurance/Medicare spikes Oct-Dec (open enrollment).

2) Effective RPM from non-ad stats:
   - affiliate: commission_per_sale x sales_per_1k_views
   - lead gen:  value_per_lead x leads_per_1k_views
   - sponsor:   sponsor_fee / expected_views x 1000
   - client/UGC: fee_per_video is payout directly (no views needed)

3) Published RPM tables / creator-reported figures as a sanity check.
   Measured RPM from your own YouTube Studio replaces all estimates.

Usage:
  python3 rpm_estimator.py                 # preset table for 10 niches
  python3 rpm_estimator.py --cpm 20 50 --minutes 12 --geo 0.9
"""
import argparse

def rpm_from_cpm(cpm, impressions=1.5, monetized=0.75, share=0.55, geo=1.0, season=1.0):
    return cpm * impressions * monetized * share * geo * season

def effective_rpm(commission=0, sales_per_1k=0, lead_value=0, leads_per_1k=0,
                  sponsor_fee=0, sponsor_views=0):
    total = commission * sales_per_1k + lead_value * leads_per_1k
    if sponsor_fee and sponsor_views:
        total += sponsor_fee / sponsor_views * 1000
    return total

# niche: (cpm_low, cpm_high, minutes, table_rpm_range, confidence, source_note)
PRESETS = {
 "Tech/SaaS UGC (client-paid)": (None, None, None, "$100-600/video", "high",
   "Payout is fee per video, not RPM. Marketplace median ~$55 vs direct $300+."),
 "Business software tutorials": (10, 30, 10, "$8-15", "medium",
   "SaaS CPM $10-30 (vidIQ via compilations); affiliate adds effective RPM."),
 "Insurance / Medicare explainers": (20, 50, 10, "$7-17", "medium",
   "Insurance CPM $20-50, RPM $7-17 (vidIQ). Q4 seasonality up to ~1.4x."),
 "Estate / inheritance / probate": (15, 45, 12, "$5-15 legal", "low-medium",
   "Legal CPM $15-45, RPM $5-15 (vidIQ); $25-41 claims treated as ceilings."),
 "Senior care costs / assisted living": (15, 40, 10, "$7-22 health svc", "low-medium",
   "Health services CPM $15-40, RPM $7-22 (vidIQ)."),
 "Government contracts for beginners": (8, 25, 12, "$5.50-13.75 business", "low",
   "No direct benchmark; proxied from business/B2B CPM."),
 "Engineering / megaprojects": (8, 22, 15, "$5-11", "low-medium",
   "Proxied from tech/business documentary CPM."),
 "History documentary": (6, 18, 20, "$3-8", "medium",
   "Long videos raise impressions/view; war/crime topics risk limited ads."),
 "Horror / dark psychology": (3, 12, 25, "$1-8", "low-medium",
   "Brand-safety drag cuts CPM and monetized rate."),
 "Animals / wildlife": (4, 12, 12, "$1.30-6", "medium",
   "Broad all-ages audience, lower advertiser intent."),
}

def ads_per_view(minutes):
    return 0.45 if minutes < 8 else 0.60 if minutes <= 15 else 0.85

def scenario(cpm_lo, cpm_hi, minutes):
    apv = ads_per_view(minutes)
    low = rpm_from_cpm(cpm_lo, apv * 0.65, monetized=1.0, geo=0.8)
    mid = rpm_from_cpm((cpm_lo+cpm_hi)/2, apv, monetized=1.0, geo=0.9)
    high = rpm_from_cpm(cpm_hi, apv * 1.3, monetized=1.0, geo=1.0, season=1.2)
    return low, mid, high

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cpm", nargs=2, type=float, help="CPM low high")
    ap.add_argument("--minutes", type=float, default=12)
    ap.add_argument("--geo", type=float, default=0.9)
    ap.add_argument("--season", type=float, default=1.0)
    a = ap.parse_args()
    if a.cpm:
        apv = ads_per_view(a.minutes)
        for label, cpm, mult in [("low", a.cpm[0], .65), ("mid", sum(a.cpm)/2, 1.0), ("high", a.cpm[1], 1.3)]:
            print(f"{label}: RPM ${rpm_from_cpm(cpm, apv*mult, 1.0, geo=a.geo, season=a.season):.2f}")
        return
    print("# RPM estimates triangulated from CPM benchmarks (2026-12-15)\n")
    print("Formula: RPM = CPM x impressions/view x monetized playback x 0.55 creator share x geo x seasonality.")
    print("Low = low CPM, ads/view x0.65, geo 0.8. Mid = mid CPM, geo 0.9. High = high CPM, ads/view x1.3, geo 1.0, Q4 season. Calibrated to published CPM->RPM ratios.\n")
    print("| Niche | CPM range | Est. RPM low | Est. RPM mid | Est. RPM high | Published table RPM | Confidence |")
    print("|---|---|---:|---:|---:|---|---|")
    for name,(lo,hi,mins,table,conf,note) in PRESETS.items():
        if lo is None:
            print(f"| {name} | - | - | - | - | {table} | {conf} |")
        else:
            l,m,h = scenario(lo,hi,mins)
            print(f"| {name} | ${lo}-{hi} | ${l:.2f} | ${m:.2f} | ${h:.2f} | {table} | {conf} |")
    print("\n## Notes\n")
    for name,(lo,hi,mins,table,conf,note) in PRESETS.items():
        print(f"- **{name}** — {note}")
    print("\nShort-form: TikTok ~$0.40-1.00/1k qualified views, YouTube Shorts ~$0.03-0.20, Instagram Reels $0/view.")
    print("Once you publish, replace estimates with measured YouTube Studio RPM by video/topic.")

if __name__ == "__main__":
    main()
