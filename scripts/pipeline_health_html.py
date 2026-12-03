#!/usr/bin/env python3
"""Render scripts/pipeline_health.py's result as one standalone HTML page: inline CSS and SVG, no script.

    python3 -I scripts/pipeline_health.py --html health.html    # the usual way in
    from pipeline_health_html import render; render(result)  # result: pipeline_health.analyse(...)

Every sentence on the page is computed from the result; the page states no finding of its own.
"""

from __future__ import annotations

import html
import math
from datetime import datetime, timedelta

esc = html.escape
PALETTE = {"awaiting-CI": "#8b5cf6", "awaiting-review": "#f59e0b", "approved": "#10b981",
           "in-merge-queue": "#3b82f6", "ci-failed": "#ef4444", "changes-requested": "#ec4899", "draft": "#94a3b8"}
TIME_ORDER = ["draft", "awaiting-CI", "awaiting-review", "approved", "in-merge-queue", "changes-requested",
              "ci-failed"]


def parse(value: str) -> datetime:
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def fh(value: float | None) -> str:
    """Hours, humanised."""
    if value is None:
        return "–"
    if value < 1:
        return f"{value * 60:.0f}m"
    return f"{value:.1f}h" if value < 48 else f"{value / 24:.1f}d"


def share(part: float, whole: float) -> str:
    return f"{part / whole:.0%}" if whole else "–"


def rate_text(value: float) -> str:
    """One decimal below ten, none above."""
    return f"{value:.1f}" if value < 10 else f"{value:.0f}"


def short_day(value: str) -> str:
    moment = datetime.fromisoformat(value)
    return f"{moment.strftime('%b')} {moment.day}"


def nice_ticks(low: float, high: float, count: int = 5) -> list[float]:
    span = max(high - low, 1e-9)
    step = 10 ** math.floor(math.log10(span / count))
    for factor in (1, 2, 2.5, 5, 10):
        if span / (step * factor) <= count:
            step *= factor
            break
    ticks, tick = [], math.floor(low / step) * step
    while tick <= high + 1e-9:
        ticks.append(round(tick, 10))
        tick += step
    return ticks


def line_chart(xs, series, *, ylabel="", log=False, band=None, bars=None, xfmt=None, yfmt=None, width=760,
               height=250) -> str:
    """xs: labels; series: [(name, colour, values, dashed)]; band: (colour, lows, highs); bars: (name, colour,
    values). Missing values are None and break the line."""
    left, right, top, bottom = 56, 14, 14, 38
    plot_w, plot_h = width - left - right, height - top - bottom
    values = [v for _, _, ys, _ in series for v in ys if v is not None]
    if band:
        values += [v for v in band[1] + band[2] if v is not None]
    if bars:
        values += [v for v in bars[2] if v is not None]
    if not values:
        return '<p class="muted">No data.</p>'
    if log:
        positive = [v for v in values if v > 0] or [1.0]
        low = math.floor(math.log10(max(min(positive), 0.01)))
        high = max(math.ceil(math.log10(max(positive))), low + 1)
        ticks = [10.0 ** k for k in range(low, high + 1)]

        def y_of(v):
            return top + plot_h - (math.log10(max(v, 10.0 ** low)) - low) / (high - low) * plot_h
    else:
        ticks = nice_ticks(0, max(values) * 1.08 or 1)
        high = max(max(values) * 1.08, ticks[-1]) or 1

        def y_of(v):
            return top + plot_h - v / high * plot_h
    n = len(xs)
    pad = plot_w / n / 2 if bars else 0.0

    def x_of(i):
        return left + pad + (i / max(n - 1, 1)) * (plot_w - 2 * pad)
    out = [f'<svg viewBox="0 0 {width} {height}" class="chart" role="img">']
    for tick in ticks:
        label = yfmt(tick) if yfmt else (f"{tick:g}" if tick < 1000 else f"{tick / 1000:g}k")
        out.append(f'<line x1="{left}" x2="{width - right}" y1="{y_of(tick):.1f}" y2="{y_of(tick):.1f}" class="grid"/>'
                   f'<text x="{left - 6}" y="{y_of(tick) + 4:.1f}" class="ax" text-anchor="end">{esc(label)}</text>')
    for i in range(0, n, max(1, n // (8 if width >= 700 else 5))):
        out.append(f'<text x="{x_of(i):.1f}" y="{height - bottom + 16}" class="ax" text-anchor="middle">'
                   f'{esc(xfmt(xs[i]) if xfmt else str(xs[i]))}</text>')
    if ylabel:
        out.append(f'<text x="12" y="{top + plot_h / 2}" class="ax" text-anchor="middle" '
                   f'transform="rotate(-90 12 {top + plot_h / 2})">{esc(ylabel)}</text>')
    if bars:
        bar_w = max(1.0, plot_w / n * 0.7)
        for i, v in enumerate(bars[2]):
            if v:
                out.append(f'<rect x="{x_of(i) - bar_w / 2:.1f}" y="{y_of(v):.1f}" width="{bar_w:.1f}" '
                           f'height="{top + plot_h - y_of(v):.1f}" fill="{bars[1]}" opacity="0.35"/>')
    if band:
        colour, lows, highs = band
        run = []
        for i in range(n + 1):
            if i < n and lows[i] is not None and highs[i] is not None:
                run.append(i)
                continue
            if len(run) > 1:
                points = [(x_of(j), y_of(highs[j])) for j in run] + [(x_of(j), y_of(lows[j])) for j in run[::-1]]
                out.append(f'<polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in points)}" fill="{colour}" '
                           'opacity="0.16"/>')
            run = []
    for _, colour, ys, dashed in series:
        segment = []
        for i in range(n + 1):
            if i < n and ys[i] is not None:
                segment.append(f"{x_of(i):.1f},{y_of(ys[i]):.1f}")
                continue
            if len(segment) == 1:
                x, y = segment[0].split(",")
                out.append(f'<circle cx="{x}" cy="{y}" r="2.2" fill="{colour}"/>')
            elif segment:
                out.append(f'<polyline points="{" ".join(segment)}" fill="none" stroke="{colour}" stroke-width="2"'
                           + (' stroke-dasharray="5 4"' if dashed else "") + "/>")
            segment = []
    out.append("</svg>")
    legend = [(name, colour, "dashed" if dashed else "") for name, colour, _, dashed in series]
    if bars:
        legend.append((bars[0], bars[1], "bars"))
    items = "".join(f'<span><i style="background:{colour};{"opacity:.4" if kind == "bars" else ""}"></i>'
                    f'{esc(name)}{" (dashed)" if kind == "dashed" else ""}</span>' for name, colour, kind in legend)
    if band:
        items += f'<span><i style="background:{band[0]};opacity:.25"></i>25th–75th percentile</span>'
    return "".join(out) + f'<div class="legend">{items}</div>'


def hbars(rows, *, colours=None, stacked=None) -> str:
    """Horizontal bars: rows of (label, value), or of (label, {key: value}) stacked in `stacked` order."""
    if not rows:
        return '<p class="muted">No data.</p>'
    totals = [sum(v.values()) if stacked else v for _, v in rows]
    top = max(totals) or 1
    out = ['<div class="hbars">']
    for (label, value), total in zip(rows, totals):
        if stacked:
            parts = "".join(f'<b style="width:{value.get(k, 0) / top * 100:.2f}%;background:{colours[k]}" '
                            f'title="{esc(k)}: {value.get(k, 0)}"></b>' for k in stacked)
        else:
            parts = f'<b style="width:{value / top * 100:.2f}%;background:var(--accent)"></b>'
        out.append(f'<div class="hb"><span class="hl">{esc(label)}</span><span class="track">{parts}</span>'
                   f'<span class="hv">{total:,}</span></div>')
    out.append("</div>")
    if stacked:
        out.append('<div class="legend">' + "".join(f'<span><i style="background:{colours[k]}"></i>{esc(k)}</span>'
                                                    for k in stacked) + "</div>")
    return "".join(out)


def panel(title: str, sub: str, body: str) -> str:
    return f'<div class="panel"><h3>{title}</h3><p class="sub">{sub}</p>{body}</div>'


def table(headers, rows, numeric_from=1, style="", text_columns=()) -> str:
    """Columns from `numeric_from` on are right-aligned, except those in `text_columns`."""
    def cls(i):
        return " class=n" if i >= numeric_from and i not in text_columns else ""
    head = "".join(f"<th{cls(i)}>{h}</th>" for i, h in enumerate(headers))
    body = "".join("<tr>" + "".join(f"<td{cls(i)}>{c}</td>" for i, c in enumerate(row)) + "</tr>" for row in rows)
    return f'<div class="table-wrap"><table style="{style}"><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>'


CSS = """
:root{--bg:#0b1020;--surface:#121a2e;--line:#24304d;--text:#e6ebf5;--muted:#93a0bd;
  --accent:#60a5fa;--good:#34d399;--bad:#f87171;--warn:#fbbf24}
@media (prefers-color-scheme: light){:root{--bg:#f7f8fb;--surface:#fff;--line:#e3e7ef;--text:#141a2a;
  --muted:#5b6782;--accent:#2563eb;--good:#059669;--bad:#dc2626;--warn:#b45309}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--text);
  font:15px/1.55 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Helvetica,Arial,sans-serif}
main{max-width:1120px;margin:0 auto;padding:28px 20px 60px}
h1{font-size:30px;margin:4px 0 6px}
h2{margin:38px 0 12px;font-size:22px}
h3{margin:0 0 6px;font-size:16px}
.eyebrow{text-transform:uppercase;letter-spacing:.08em;font-size:12px;color:var(--muted);font-weight:600}
.lede{color:var(--muted);max-width:760px}
.small{font-size:12.5px}
.muted{color:var(--muted)}
.tiles{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:12px;margin:18px 0}
.tile{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.tile .v{font-size:28px;font-weight:700}
.tile .k{font-weight:600}
.tile .d{font-size:12.5px;color:var(--muted);margin-top:4px}
.panel{background:var(--surface);border:1px solid var(--line);border-radius:12px;padding:16px 18px;margin:12px 0}
.sub{color:var(--muted);font-size:13.5px;margin:2px 0 10px}
.grid-2{display:grid;grid-template-columns:1fr 1fr;gap:12px}
@media (max-width:860px){.grid-2{grid-template-columns:1fr}}
.table-wrap{overflow-x:auto}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{border-bottom:1px solid var(--line);padding:8px;text-align:left;vertical-align:top}
th{font-size:12.5px;color:var(--muted);font-weight:600}
td.n,th.n{text-align:right;white-space:nowrap}
.dot{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:7px}
.good{color:var(--good)}
.bad{color:var(--bad)}
.warn{color:var(--warn)}
.flat{color:var(--muted)}
.diag{border-radius:12px;padding:14px 18px;margin:14px 0;border:1px solid var(--line);background:var(--surface)}
.diag.bad{border-left:5px solid var(--bad)}
.diag.good{border-left:5px solid var(--good)}
.findings li{margin:6px 0}
svg.chart{width:100%;height:auto;display:block}
svg .grid{stroke:var(--line);stroke-width:1}
svg .ax{fill:var(--muted);font-size:11px}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:12.5px;color:var(--muted);margin-top:6px}
.legend i{display:inline-block;width:12px;height:12px;border-radius:3px;margin-right:6px;vertical-align:-1px}
.hbars .hb{display:grid;grid-template-columns:150px 1fr 64px;align-items:center;gap:10px;margin:5px 0;font-size:13.5px}
.hbars .track{display:flex;height:16px;background:color-mix(in srgb,var(--line) 55%,transparent);border-radius:4px;overflow:hidden}
.hbars b{display:block;height:100%}
.hbars .hv{text-align:right;color:var(--muted)}
code{font-size:13px;background:color-mix(in srgb,var(--line) 60%,transparent);padding:1px 5px;border-radius:4px}
.prose{max-width:860px}
"""


def render(result: dict) -> str:  # noqa: C901 - one page, section by section
    stages = {s["stage"]: s for s in result["stages"]}
    limits = result.get("thresholds") or {}
    drain, cohort = limits.get("growth_drain_hours", 0.5), limits.get("min_stall_cohort", 20)
    slowdown, fall = limits.get("slowdown_factor", 2.0), limits.get("throughput_fraction", 0.75)
    live, people, ci = result.get("live"), result.get("people") or {}, result.get("ci") or {}
    window, baseline = result["window_hours"], result["baseline_hours"]
    merged, base_merged = result["merged_per_hour"], result["baseline_merged_per_hour"]
    opened, base_opened = result["opened_per_hour"], result["baseline_opened_per_hour"]

    def versus(now_value, base_value):
        if not base_value:
            return ""
        ratio = now_value / base_value
        if abs(ratio - 1) < 0.1:
            return '<span class="flat">≈ baseline</span>'
        return f'<span class="{"good" if ratio > 1 else "bad"}">{"▲" if ratio > 1 else "▼"} {ratio:.0%} of baseline</span>'

    # ------------------------------------------------------------------ tiles and diagnosis
    tiles = [(f"{result['open_prs']:,}", "open pull requests",
              f"{live['open'] - live['open_draft']:,} ready for review · {live['open_draft']:,} drafts" if live else ""),
             (f"{opened:.1f}", f"opened per hour, last {window:.0f} h", f"{versus(opened, base_opened)} ({base_opened:.1f}/h before)"),
             (f"{merged:.1f}", f"merged per hour, last {window:.0f} h", f"{versus(merged, base_merged)} ({base_merged:.1f}/h before)")]
    waiting = result.get("unqueued")
    if waiting:
        unread = int(waiting.get("checks_unread") or 0)
        tiles.append((f"{int(waiting['no_visible_blocker'])}", "no blocker found among the checks shown",
                      f"of {int(waiting['total'])} approved at the exact head with every required check passed, not "
                      f"queued · {int(live['merge_queue_entries'] or 0)} in the merge queue now"
                      + (f" · {unread} not judged (checks unread)" if unread else "")))
    run = result.get("runway")
    if run and run["runway_days"]:
        tiles.append((f"{run['runway_days']:.0f}d", "runway of ready tasks",
                      f"{run['ready_tasks']:,} ready ÷ {rate_text(run['taken_per_day_7d'])} taken a day by merged "
                      "PRs (7 d)"))
    tiles_html = '<div class="tiles">' + "".join(
        f'<div class="tile"><div class="v">{v}</div><div class="k">{esc(k)}</div><div class="d">{d}</div></div>'
        for v, k, d in tiles) + "</div>"

    cause, found = result["cause"], result["anomalies"]
    if cause and cause["kind"] == "stage":
        lines = [f"<p><b>Throughput is down</b> ({merged:.1f}/h against {base_merged:.1f}/h). Cause: "
                 f"<b>{esc(cause['stage'])}</b> — {esc(cause['why'])}.</p>"]
        lines += [f"<p>Also: <b>{esc(a['stage'])}</b> — {esc(a['why'])}.</p>" for a in found[1:]]
    elif cause and cause["kind"] == "insufficient_data":
        lines = [f"<p><b>Not enough baseline to judge throughput</b> ({merged:.1f}/h over the last {window:.0f} h).</p>"]
        lines += [f"<p>Building: <b>{esc(a['stage'])}</b> — {esc(a['why'])}.</p>" for a in found]
    elif cause and cause["kind"] == "incomplete_data":
        lines = [f"<p><b>No diagnosis:</b> {esc(result.get('gaps_summary') or cause['why'])}.</p>"]
    elif cause:
        lines = [f"<p><b>Throughput is down</b> ({merged:.1f}/h against {base_merged:.1f}/h): {esc(cause['why'])}.</p>"]
        lines += [f"<p>Also: <b>{esc(a['stage'])}</b> — {esc(a['why'])}.</p>" for a in found]
    elif found:
        lines = [f"<p><b>Throughput is holding</b> at {share(merged, base_merged)} of baseline, but the queue is building:</p><ul>"]
        lines += [f"<li><b>{esc(a['stage'])}</b> — {esc(a['why'])}.</li>" for a in found] + ["</ul>"]
    else:
        lines = [f"<p><b>Throughput is normal</b> ({share(merged, base_merged)} of baseline); no project-owned stage is "
                 "backing up.</p>"]
    alarm = found or (cause and cause["kind"] not in ("insufficient_data", "incomplete_data"))
    diagnosis = (f'<div class="diag {"bad" if alarm else "good"}"><div class="eyebrow">Diagnosis: the last '
                 f'{window:.0f} h against the {baseline / 24:.0f} days before</div>{"".join(lines)}</div>')

    # ------------------------------------------------------------------------ findings
    findings = []
    findings.append(f"<b>Throughput:</b> {result['merged_count']:,} merges in the last {window:.0f} h ({merged:.1f}/h), "
                    f"{merged / base_merged:.1f}× the baseline, on {opened / base_opened:.1f}× the intake."
                    if base_merged and base_opened else f"<b>Throughput:</b> {result['merged_count']:,} merges in the "
                    f"last {window:.0f} h.")
    st7, lat = result.get("stage_time_7d") or {}, result.get("latency_7d") or {}
    if st7 and lat.get("open_to_merge", {}).get("n"):
        author = st7["changes-requested"]["share"] + st7["ci-failed"]["share"]
        findings.append(
            f"<b>Where the time goes:</b> of the time pull requests merged in the last 7 days spent open, "
            f"{st7['awaiting-review']['share']:.0%} was waiting for a review and {st7['approved']['share']:.0%} approved "
            f"but not yet queued; CI took {st7['awaiting-CI']['share']:.0%}, their authors {author:.0%}, drafting "
            f"{st7['draft']['share']:.0%} and the merge queue {st7['in-merge-queue']['share']:.0%}. Opening to merge: "
            f"median {fh(lat['open_to_merge']['p50'])}, 75th percentile {fh(lat['open_to_merge']['p75'])}.")
    approvals, admissions = people.get("approvals") or [], people.get("admissions") or []
    if approvals and admissions:
        total_a, total_q = sum(n for _, n in approvals), sum(n for _, n in admissions)
        queuer = "" if admissions[0][0] == approvals[0][0] else f"{esc(admissions[0][0])} "
        text = (f"<b>Who approves and queues:</b> in the last 7 days {esc(approvals[0][0])} gave "
                f"{approvals[0][1] / total_a:.0%} of the approvals and {queuer}made "
                f"{admissions[0][1] / total_q:.0%} of the merge-queue admissions.")
        gaps = result.get("approval_gaps") or []
        if gaps and gaps[0]["hours"] >= 4:
            start, end = parse(gaps[0]["from"]), parse(gaps[0]["to"])
            until = "and is still running" if gaps[0].get("ongoing") else f"to {end.strftime('%a %d %b %H:%M')} UTC"
            since = ("from before " if gaps[0].get("from_period_start") else "from ") + start.strftime("%a %d %b %H:%M")
            text += (f" In the last 14 days, the longest stretch with no approval at all has lasted "
                     f"{'at least ' if gaps[0].get('from_period_start') else ''}{gaps[0]['hours']:.1f} h, {since} UTC "
                     f"{until}.")
        findings.append(text)
    covered = [h for h in result.get("history") or [] if h.get("covered")]
    falls = [h for h in covered if h["cause"] and h["cause"]["kind"] not in ("insufficient_data", "incomplete_data")]
    if falls:
        last = falls[-1]["cause"]
        named = (f"<i>{esc(last['stage'])}</i>" if last["kind"] == "stage" else "fewer pull requests arriving"
                 if last["kind"] == "intake" else "nothing the queue shows")
        findings.append(f"<b>Earlier days:</b> replayed at the same hour on the {len(covered)} of the last seven days "
                        f"the snapshot covers, the test found merges down {'once' if len(falls) == 1 else f'{len(falls)} times'}, "
                        f"last over the {window:.0f} h to {falls[-1]['as_of'][:16].replace('T', ' ')} UTC, explained by "
                        f"{named}.")
    if waiting and waiting["total"]:
        parts = "; ".join(f"{n} {esc(reason)}" for reason, n in waiting["reasons"].items())
        one = waiting["total"] == 1
        findings.append(f"<b>Approved, not queued:</b> {waiting['total']} pull request{'' if one else 's'} "
                        f"{'has a standing approval of its' if one else 'have a standing approval of their'} exact head "
                        f"and every required check passed but {'is' if one else 'are'} not queued (median "
                        f"{fh(waiting['median_hours_since_approval'])} since the approval): {parts}.")
    claims = result.get("stale_claims")
    if claims:
        hourly = result.get("hourly") or {}
        then = hourly.get("depth", {}).get("draft", [None])[0]
        findings.append(f"<b>Drafts:</b> {claims['drafts']:,} open drafts"
                        + (f" ({then:,} on {short_day(hourly['start'][:10])})" if then is not None else "")
                        + f"; {claims['no_push_3d']} have had no push for 3 days and {claims['no_push_7d']} for 7."
                        + (f" They name {claims['ready_tasks_named']:,} ready tasks, which next_task.py skips."
                           if claims.get("ready_tasks_named") is not None else ""))
    jobs = ci.get("jobs") or []
    if jobs:
        first, last = jobs[0], jobs[-1]
        b0, b1 = first["pull_request.build"]["p50"], last["pull_request.build"]["p50"]
        text = "<b>CI:</b> "
        if last["pull_request.wait"]["p50"] is not None:
            text += f"jobs waited a median {last['pull_request.wait']['p50'] * 60:.0f} s for a runner on {short_day(last['day'])}"
        if last["merge_group.build"]["p50"] is not None:
            text += f"; merge-group builds took {last['merge_group.build']['p50']:.0f} min"
        if b0 and b1:
            text += f"; the pull-request build job's median went from {b0:.0f} min on {short_day(first['day'])} to {b1:.0f} min"
        rates = [r["pull_request"]["failure_rate"] for r in ci.get("daily", []) if r["pull_request"]["failure_rate"] is not None]
        if rates:
            typical = sorted(rates)[len(rates) // 2]
            spikes = [r["day"] for r in ci["daily"] if (r["pull_request"]["failure_rate"] or 0) >= max(2 * typical, 0.10)]
            if spikes:
                text += (f". Pull-request builds failed at {max(rates):.0%} at worst (median day {typical:.0%}), on "
                         + ", ".join(short_day(d) for d in spikes))
        findings.append(text + ".")
    exits = (result.get("queue") or {}).get("exits") or {}
    groups = result.get("merge_groups") or {}
    if exits:
        total = sum(exits.values())
        text = (f"<b>Merge queue:</b> {exits.get('merged', 0) / total:.0%} of {total:,} exits since the baseline began "
                f"were merges; {exits.get('failed_checks', 0)} for failed checks, {exits.get('merge_conflict', 0)} for "
                f"conflicts, {exits.get('manual', 0)} by hand.")
        if groups.get("failed"):
            text += (f" One pull request that breaks the build fails every group built behind it: {groups['failed']} of "
                     f"{groups['runs']:,} merge-group runs failed, {groups.get('merged_later', 0)} of them for a pull "
                     "request that merged after the group was built.")
        findings.append(text)
    if run and run["runway_days"]:
        findings.append(f"<b>Runway:</b> {run['ready_tasks']:,} ready tasks against about {rate_text(run['taken_per_day_7d'])} "
                        f"taken a day by merged pull requests is roughly {run['runway_days']:.0f} days, with "
                        f"{run['nodes_to_expand']:,} nodes still to expand behind them.")
    findings_html = ('<div class="panel"><h3>What stands out</h3><ul class="findings">'
                     + "".join(f"<li>{f}</li>" for f in findings) + "</ul></div>")

    # --------------------------------------------------------------------------- stage table
    rows = []
    for name, stage in stages.items():
        mark = "" if stage["owned_by_project"] else "*"
        dwell, normal = stage["median_dwell_hours"], stage["baseline_median_dwell_hours"]
        ratio = ""
        if dwell and normal:
            r = dwell / normal
            ratio = f' <span class="{"bad" if r >= slowdown else "warn" if r >= 1.3 else "good"}">×{r:.1f}</span>'
        conflicts = (live or {}).get("conflicting_by_stage", {}).get(name, 0)
        surviving = stage["stall_horizon_surviving"]
        rows.append([
            f'<span class="dot" style="background:{PALETTE[name]}"></span><b>{esc(name)}</b>{mark}'
            f'<div class="small muted">{esc(stage["description"])}</div>',
            f"{stage['depth']:,}" + (f'<div class="small muted">{conflicts} conflicting</div>' if conflicts else ""),
            f"{fh(stage['median_waiting_hours'])}<div class='small muted'>p90 {fh(stage['p90_waiting_hours'])} · "
            f"n={stage['waiting_count']}</div>",
            fh(stage["oldest_waiting_hours"] if stage["waiting_count"] else None),
            f"{stage['entered_per_hour']:.1f} / {stage['left_per_hour']:.1f}<div class='small muted'>before: "
            f"{stage['baseline_entered_per_hour']:.1f} / {stage['baseline_left_per_hour']:.1f}</div>",
            f"{fh(dwell)}{ratio}<div class='small muted'>before: {fh(normal)} · n={stage['dwell_completions']}/"
            f"{stage['dwell_cohort']}</div>",
            ("–" if surviving is None else f"{surviving:.0%}") + f"<div class='small muted'>at {fh(stage['stall_horizon_hours'])}</div>"])
    stage_table = table(["Stage", "Depth now", "Waiting now<div class=small>median</div>", "Oldest",
                         f"In / out per hour<div class=small>last {window:.0f} h</div>",
                         "Median dwell<div class=small>Kaplan–Meier</div>", f"Still in stage at {slowdown:g}× normal dwell"], rows)
    note = ("* waiting on the author (a failed build, or changes requested at the exact head) or a draft: reported, "
            "never blamed.")
    if live:
        note += (f" Depth is each open pull request's live state; rates and dwell come from the rebuilt history. "
                 f"Waiting ages are read only where the two agree ({live['rebuilt_agrees']:,} of "
                 f"{live.get('observed', live['open']):,} whose live stage was observed).")
        if live.get("inferred"):
            note += (f" For {live['inferred']:,} more, the rollup did not hold every required check, so the "
                     "rebuilt stage stands in for the live one.")
        unknown = live.get("mergeable", {}).get("UNKNOWN", 0)
        if unknown:
            note += (f" Conflict counts are a lower bound: GitHub had not worked out whether {unknown:,} open pull "
                     "requests merge cleanly.")

    time_html = ""
    if st7:
        bar = "".join(f'<b style="width:{st7[s]["share"] * 100:.2f}%;background:{PALETTE[s]}" title="{esc(s)}"></b>'
                      for s in TIME_ORDER)
        time_html = (f'<div class="panel"><h3>Where merged pull requests spent their time</h3><p class="sub">Hours '
                     f'that the {lat["open_to_merge"]["n"]:,} pull requests merged in the last 7 days spent in each '
                     f'stage, summed ({lat.get("opened_as_draft", 0):,} opened as drafts).</p>'
                     f'<div class="hbars"><div class="hb" style="grid-template-columns:0 1fr 0"><span></span>'
                     f'<span class="track" style="height:26px">{bar}</span><span></span></div></div>'
                     + table(["Stage", "Share of open time", "Median per PR", "Mean per PR"],
                             [[f'<span class="dot" style="background:{PALETTE[s]}"></span>{esc(s)}',
                               f"{st7[s]['share']:.1%}", fh(st7[s]["median_hours"]), fh(st7[s]["mean_hours"])]
                              for s in TIME_ORDER], style="max-width:560px") + "</div>")
    side = ""
    if waiting:
        side += ('<div class="panel"><h3>Approved, not queued: why</h3><p class="sub">Open pull requests, neither '
                 'drafts nor queued, whose required checks\' newest runs all passed and that have a standing approval '
                 'of their exact head, by the first thing GitHub shows that stands between them and the queue under '
                 'CONTRIBUTING.md and <code>scripts/queue/preflight.py</code> (leaving out preflight\'s missing Codex '
                 'verdict, which every pull request has while Codex gives none). The last row is what is left when '
                 'none of these shows: preflight checks more than this page can see, so it is not a count of pull '
                 'requests ready to merge.</p>'
                 + table(["What stands in the way", "PRs"], [[esc(k), int(v)] for k, v in waiting["reasons"].items()])
                 + ((f'<p class="small muted">1 more is not judged: the rollup did not hold all its required checks.</p>'
                     if int(waiting.get("checks_unread") or 0) == 1 else
                     f'<p class="small muted">{int(waiting["checks_unread"])} more are not judged: the rollup did not '
                     'hold all their required checks.</p>') if waiting.get("checks_unread") else "")
                 + "</div>")
    if claims:
        claim_rows = [["Open drafts", claims["drafts"]], ["no push for 3+ days", claims["no_push_3d"]],
                      ["no push for 7+ days", claims["no_push_7d"]]]
        if claims.get("ready_tasks_named") is not None:
            claim_rows += [["ready tasks they name", claims["ready_tasks_named"]],
                           ["… named by drafts idle 7+ days", claims["ready_tasks_named_idle_7d"]]]
        side += ('<div class="panel"><h3>Draft claims</h3><p class="sub">A draft claims the tasks it names; '
                 '<code>next_task.py</code> skips them.</p>' + table(["", ""], claim_rows) + "</div>")
    side_html = f'<div class="grid-2">{side}</div>' if side else ""

    age = result.get("age")
    age_html = hbars([(row["bucket"], {"ready": row["ready"], "draft": row["draft"]}) for row in age],
                     colours={"ready": "#f59e0b", "draft": "#94a3b8"}, stacked=["ready", "draft"]) if age else ""
    rounds = result.get("review_rounds") or {}
    labels = {"1": "approved first time", "2": "2 rounds", "3": "3 rounds", "4": "4 rounds", "5": "5 rounds",
              "6": "6 or more"}
    rounds_html = hbars([(labels[k], rounds.get("rounds", {}).get(k, 0)) for k in labels]) if rounds.get("n") else ""

    # -------------------------------------------------------------------------------- charts
    series = result.get("series_daily") or []
    merges_html = line_chart([r["day"] for r in series],
                             [("merged, trailing 7 days", "#10b981",
                               [r["merged_7d"] if r["complete_7d"] else None for r in series], False),
                              ("opened, trailing 7 days", "#f59e0b",
                               [r["opened_7d"] if r["complete_7d"] else None for r in series], True)],
                             bars=("merged that day", "#10b981", [r["merged"] for r in series]), xfmt=short_day,
                             ylabel="pull requests") if series else ""
    latency = result.get("latency") or []

    def quart(metric, q):
        return [row[metric][q] if row["n"] >= 3 else None for row in latency]
    latency_html = line_chart([r["day"] for r in latency],
                              [("opening → merge (median)", "#10b981", quart("open_to_merge", "p50"), False),
                               ("opening → first queue admission (median)", "#f59e0b", quart("open_to_admission", "p50"), False),
                               ("first admission → merge (median)", "#3b82f6", quart("admission_to_merge", "p50"), False),
                               ("ready for review → merge (median)", "#8b5cf6", quart("ready_to_merge", "p50"), True)],
                              band=("#10b981", quart("open_to_merge", "p25"), quart("open_to_merge", "p75")), log=True,
                              xfmt=short_day, ylabel="hours (log scale)", yfmt=lambda v: f"{v:g}h") if latency else ""
    hourly = result.get("hourly") or {}
    depth_owned = depth_author = ""
    if hourly:
        start = parse(hourly["start"])
        count = len(hourly["depth"]["draft"])
        xs = [(start + timedelta(hours=i)).date().isoformat() for i in range(count)]
        depth_owned = line_chart(xs, [(s, PALETTE[s], hourly["depth"][s], False)
                                      for s in ("awaiting-CI", "awaiting-review", "approved", "in-merge-queue")],
                                 xfmt=short_day, ylabel="open PRs in stage")
        depth_author = line_chart(xs, [(s, PALETTE[s], hourly["depth"][s], False)
                                       for s in ("ci-failed", "changes-requested", "draft")],
                                  xfmt=short_day, ylabel="open PRs in stage")

    # ------------------------------------------------------------------ queue, people, runway
    queued_hours = (result.get("queue") or {}).get("queued_hours") or {}
    total_exits = sum(exits.values()) or 1
    queue_html = table(["Left the queue because", "PR exits", "Share", "Median time queued", "75th percentile"],
                       [[esc(reason.replace("_", " ")), f"{n:,}", f"{n / total_exits:.1%}",
                         fh(queued_hours.get(reason, {}).get("p50")), fh(queued_hours.get(reason, {}).get("p75"))]
                        for reason, n in exits.items()]) if exits else '<p class="muted">No exits.</p>'
    submissions = people.get("submissions") or []
    sub_html = ""
    if submissions:
        totals = {k: sum(r[k] for r in submissions) for k in ("opened", "merged", "open", "open_draft", "closed")}

        def sub_row(name, r):
            return [name, f"{r['opened']:,}", share(r["opened"], totals["opened"]),
                    f"{r['merged']:,} <span class='muted small'>({share(r['merged'], r['opened'])})</span>",
                    f"{r['open']:,}", f"{r['open_draft']:,}", f"{r['closed']:,}"]
        rows = [sub_row(esc(r["author"]), r) for r in submissions[:12]]
        rest = submissions[12:]
        if rest:
            rows.append(sub_row(f"{len(rest)} other authors", {k: sum(r[k] for r in rest) for k in totals}))
        rows.append(sub_row("<b>All authors</b>", totals))
        sub_html = table(["Author", "PRs opened", "Share", "Merged since", "Still open", "of which drafts",
                          "Closed unmerged"], rows)

    def ranking(pairs, who, what):
        total = sum(n for _, n in pairs) or 1
        return table([who, what, "Share"], [[esc(name), f"{n:,}", f"{n / total:.0%}"] for name, n in pairs[:10]])
    gaps_html = table(["No approval from (UTC)", "until", "gap"],
                      [[("before " if g.get("from_period_start") else "") + parse(g["from"]).strftime("%a %d %b %H:%M"),
                        "now (still running)" if g.get("ongoing") else parse(g["to"]).strftime("%a %d %b %H:%M"),
                        ("≥ " if g.get("from_period_start") else "") + f"{g['hours']:.1f} h"]
                       for g in (result.get("approval_gaps") or [])[:4]], numeric_from=2,
                      style="max-width:520px")
    runway_html = ""
    if run:
        taken = run["taken_by_day"]
        complete = [d for d in sorted(taken) if d < result["generated_at"][:10]]
        phases = run.get("phases") or {}
        runway_html = (f'<div class="prose"><p>The site\'s <code>tasks.json</code> (from <code>main</code> at '
                       f'{esc(run.get("tasks_commit_date") or "?")}) lists <b>{run["ready_tasks"]:,} ready tasks</b>: '
                       f'{phases.get("statement", 0):,} statements to write and {phases.get("proof", 0):,} proofs, '
                       f'with {run["nodes_to_expand"]:,} nodes of the graph still to expand. Over the last seven '
                       f'complete days, merged pull requests took <b>{rate_text(run["taken_per_day_7d"])} tasks a day</b> on '
                       f'their <code>Tasks:</code> lines, so the ready list alone would last about '
                       f'<b>{fh(run["runway_days"] * 24) if run["runway_days"] else "–"}</b> at that pace.</p>'
                       '<p class="small muted">A rough model, not a forecast: tasks unlock as their prerequisites are '
                       'proved and expansions add new ones, a pull request\'s <code>Tasks:</code> line is what it '
                       'claims, and tasks differ in difficulty.</p></div>'
                       + line_chart(complete, [], bars=("tasks taken by PRs merged that day", "#10b981",
                                                        [taken[d] for d in complete]), xfmt=short_day,
                                    ylabel="tasks"))

    # --------------------------------------------------------------------------------- CI
    daily = ci.get("daily") or []
    xs = [r["day"] for r in daily]

    def ci_series(event, key, scale=1.0):
        return [(r[event][key] * scale) if r[event][key] is not None else None for r in daily]
    failure_html = line_chart(xs, [("PR builds", "#ef4444", ci_series("pull_request", "failure_rate", 100), False),
                                   ("merge-group builds", "#3b82f6", ci_series("merge_group", "failure_rate", 100), False)],
                              xfmt=short_day, ylabel="% of finished runs failed", yfmt=lambda v: f"{v:g}%", width=480)
    volume_html = line_chart(xs, [("PR runs", "#f59e0b", [r["pull_request"]["runs"] for r in daily], False),
                                  ("PR runs cancelled", "#94a3b8", [r["pull_request"]["cancelled"] for r in daily], True),
                                  ("merge-group runs", "#3b82f6", [r["merge_group"]["runs"] for r in daily], False)],
                             xfmt=short_day, ylabel="CI runs per day", width=480)
    minutes_html = line_chart(xs, [("PR run, median", "#f59e0b", ci_series("pull_request", "minutes_p50"), False),
                                   ("PR run, p90", "#f59e0b", ci_series("pull_request", "minutes_p90"), True),
                                   ("merge-group run, median", "#3b82f6", ci_series("merge_group", "minutes_p50"), False),
                                   ("merge-group run, p90", "#3b82f6", ci_series("merge_group", "minutes_p90"), True)],
                              xfmt=short_day, ylabel="minutes, start to finish")
    jx = [r["day"] for r in jobs]

    def job_series(key, q):
        return [r[key][q] for r in jobs]
    build_html = line_chart(jx, [("PR build job, median", "#f59e0b", job_series("pull_request.build", "p50"), False),
                                 ("PR build job, p90", "#f59e0b", job_series("pull_request.build", "p90"), True),
                                 ("merge-group build job, median", "#3b82f6", job_series("merge_group.build", "p50"), False),
                                 ("merge-group build job, p90", "#3b82f6", job_series("merge_group.build", "p90"), True)],
                            xfmt=short_day, ylabel="minutes", width=480) if jobs else ""
    wait_html = line_chart(jx, [("PR jobs, median", "#f59e0b", job_series("pull_request.wait", "p50"), False),
                                ("PR jobs, p90", "#f59e0b", job_series("pull_request.wait", "p90"), True),
                                ("merge-group jobs, median", "#3b82f6", job_series("merge_group.wait", "p50"), False),
                                ("merge-group jobs, p90", "#3b82f6", job_series("merge_group.wait", "p90"), True)],
                           xfmt=short_day, ylabel="minutes queued for a runner", width=480) if jobs else ""

    def verdict(h):
        cause = h["cause"]
        said = ("throughput normal" if not cause else "not enough baseline" if cause["kind"] == "insufficient_data"
                else "no diagnosis: data missing" if cause["kind"] == "incomplete_data"
                else f"merges down: {cause['stage']}" if cause["kind"] == "stage"
                else "merges down: fewer arriving" if cause["kind"] == "intake" else "merges down: unexplained")
        return said + (f"; building: {', '.join(sorted({a['stage'] for a in h['anomalies']}))}" if h["anomalies"] else "")
    history_html = table(["As of (UTC)", "Merged/h", "Baseline/h", "Opened/h", "Verdict"], [
        [esc(h["as_of"][:16].replace("T", " ")), f"{h['merged_per_hour']:.1f}", f"{h['baseline_merged_per_hour']:.1f}",
         f"{h['opened_per_hour']:.1f}",
         esc(verdict(h))] for h in result.get("history") or [] if h.get("covered")], text_columns=(4,))
    disagreements = table(["rebuilt → live", "PRs"], [[esc(k), n] for k, n in (live or {}).get("disagreements", [])[:8]],
                          style="max-width:460px") if live else ""

    # ------------------------------------------------------------------------------- page
    fetched = result.get("snapshot_fetched_at") or result["generated_at"]
    freshness = (f"As of {esc(result['generated_at'].replace('T', ' ').replace('Z', ' UTC'))} (snapshot taken "
                 f"{esc(fetched.replace('T', ' ').replace('Z', ' UTC'))}). Recent window {window:.0f} h; baseline the "
                 f"{baseline / 24:.0f} days before it.")
    if result.get("data_gaps"):
        freshness += f" For this period {esc(result.get('gaps_summary') or 'the snapshot is incomplete')}, so the diagnosis is withheld."
    two = '<div class="grid-2">{}</div>'
    age_rounds = two.format(
        (f'<div class="panel"><h3>Age of open pull requests</h3><p class="sub">Time since each open pull request '
         f'was created.</p>{age_html}</div>' if age_html else "")
        + (f'<div class="panel"><h3>Review rounds per pull request</h3><p class="sub">Pull requests merged since the '
           f'baseline began ({rounds.get("n", 0):,}), by change requests received plus one. '
           f'{rounds.get("never_awaited_review", 0):,} never waited in <i>awaiting-review</i>.</p>'
           f'{rounds_html}</div>' if rounds_html else ""))
    people_html = ""
    if submissions or approvals:
        people_html = (
            '<h2>Who opens, approves and queues</h2>'
            '<p class="prose small muted">Every merge needs an approval at the exact head and an account with write '
            'access to queue it (CONTRIBUTING.md, How PRs merge). An account may run review or queueing agents.</p>'
            + (f'<div class="panel"><h3>Pull requests opened, last 7 days</h3><p class="sub">By author, drafts included, '
               f'and where those pull requests stood at the end.</p>{sub_html}</div>' if sub_html else "")
            + two.format(f'<div class="panel"><h3>Approvals, last 7 days</h3>{ranking(approvals, "Reviewer", "Approvals")}</div>'
                         f'<div class="panel"><h3>Merge-queue admissions, last 7 days</h3>'
                         f'{ranking(admissions, "Queued by", "Admissions")}</div>')
            + f'<div class="panel"><h3>Longest stretches with no approval, last 14 days</h3>{gaps_html}</div>')
    ci_html = two.format(
        panel("Failed builds", "Share of finished CI runs that failed, per day; cancelled runs are left out.",
              failure_html)
        + panel("CI volume", "CI runs created per day; a push to a pull request cancels its running build.",
                volume_html))
    estimated = int(ci.get("estimated_finishes") or 0)
    ci_html += panel("Run time", "CI runs, start to finish, per day." + (
        (f" 1 failed run is left out: GitHub may have moved its update time and its jobs were not read, so when it "
         "finished is an estimate." if estimated == 1 else
         f" {estimated:,} failed runs are left out: GitHub may have moved their update time and their jobs were not "
         "read, so when they finished is an estimate." if estimated else "")), minutes_html)
    if jobs:
        ci_html += two.format(
            panel("Build job time", f"The <code>build</code> job, from a sample of {ci.get('sampled_runs', 0):,} runs.",
                  build_html)
            + panel("Wait for a runner", "How long each job of the sample sat queued before a runner took it.",
                    wait_html))
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><meta name="color-scheme" content="dark light">
<title>Pipeline health — {esc(result.get('repo') or '')}</title><style>{CSS}</style></head><body><main>
<p class="eyebrow">Pipeline health · {esc(result.get('repo') or '')}</p>
<h1>How is the pipeline doing?</h1>
<p class="lede">The flow of pull requests: where they wait, why the merge queue lets them go, who moves them, how long
the ready tasks last, and how CI is doing. The per-stage method is Tau Ceti's
(<a href="https://taucetiproject.org/health.html">health page</a>); scripts/pipeline_health.md says how each number is
made.</p>
<p class="small muted">{freshness}</p>
{tiles_html}
{diagnosis}
{findings_html}
<h2>Where pull requests wait</h2>
<div class="panel"><h3>Pull requests by lifecycle stage</h3><p class="sub">The repository has no lifecycle labels, so
each pull request's stage history is rebuilt from its timeline and the CI runs on its head. Stages are in pipeline
order: a stage is only the bottleneck if the ones feeding it keep up.</p>{stage_table}
<p class="small muted">{note}</p></div>
{time_html}
{side_html}
{age_rounds}
<div class="panel"><h3>Merges, trailing seven days</h3><p class="sub">Pull requests merged in each trailing seven-day
window (bars: that day alone), with those opened.</p>{merges_html}</div>
<div class="panel"><h3>Time to merge</h3><p class="sub">Pull requests merged each day: medians, with the 25th–75th
percentile band of opening to merge. <i>Admission</i> is a pull request's first entry into the merge queue; drafts
are claims, so <i>ready for review → merge</i> leaves the drafting out.</p>{latency_html}</div>
<div class="panel"><h3>Project-owned stages over time</h3><p class="sub">Open pull requests in each stage, hourly, from
the rebuilt history. <i>approved</i> is the backlog of approved pull requests nobody has queued.</p>{depth_owned}</div>
<div class="panel"><h3>Author-owned stages and drafts over time</h3>{depth_author}</div>
<h2>Merge queue</h2>
<div class="panel"><p class="sub">Why pull requests left GitHub's merge queue since the baseline began, from the
timeline's removal events, with how long they had been queued.</p>{queue_html}</div>
{people_html}
{('<h2 id="runway">When do we run out of work?</h2>' + runway_html) if runway_html else ""}
<h2>CI</h2>
{ci_html}
<h2>Is the diagnosis stable?</h2>
<div class="panel"><p class="sub">The same test replayed at the same hour on each of the last seven days that the
snapshot covers ({sum(1 for h in result.get("history") or [] if h.get("covered"))} of {len(result.get("history") or [])}),
from the rebuilt history alone.</p>{history_html}</div>
<h2 id="method">Method in brief</h2>
<div class="prose small"><p>A pull request's stage at an instant is, in order: closed or merged (none); <i>draft</i>;
<i>in-merge-queue</i> between its queue entry and removal; <i>awaiting-CI</i> or <i>ci-failed</i> from the CI runs on
its head commit, newest first, cancelled runs skipped and a run going after an older pass reopening nothing (a head
whose every run was cancelled is <i>changes-requested</i> when a change request stands on it, as Codex cancels the run
of a head it rejects, and <i>awaiting-CI</i> otherwise); <i>changes-requested</i> when a reviewer's latest standing review asks for
changes on the head, <i>approved</i> when one approves the exact head and none asks for changes; otherwise
<i>awaiting-review</i>, which includes a change request on an earlier head that still stands. Head commits come from
the CI runs they triggered and from force pushes. The per-stage arithmetic is Tau Ceti's: arrival and departure rates against the baseline,
Kaplan–Meier median dwell over the spells that began in each period, <i>filling</i> as more than
{drain:g} h of extra work at the normal pace, <i>stalled</i> as over half of a cohort of at least {cohort} still in the
stage at {slowdown:g}× its normal dwell, and a fall in merges below {fall:.0%} of the baseline explained by the worst
such project-owned stage, a thinner intake, both, or neither.</p>
{('<p>Live and rebuilt stages of the open pull requests disagree most often as follows:</p>' + disagreements) if disagreements else ''}
</div>
</main></body></html>"""
