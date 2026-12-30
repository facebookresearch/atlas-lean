# Cake cutting in the Robertson-Webb query model

The cake is $[0,1]$. Each of $n \ge 1$ agents has a valuation $V_i$, a nonatomic measure on $[0,1]$ with $V_i([0,1]) = 1$, absolutely
continuous with respect to length or at least assigning zero value to points. Robertson–Webb queries are evaluation queries
$\mathrm{eval}_i(x, y) = V_i([x, y])$ and cut queries $\mathrm{cut}_i(x, \alpha) =$ the least $y \ge x$ with $V_i([x, y]) = \alpha$, defined for
$0 \le \alpha \le V_i([x, 1])$ (such $y$ exists by continuity). An allocation assigns to each agent a finite union $A_i$ of intervals, with
disjoint interiors; it is proportional if $V_i(A_i) \ge 1/n$ for every $i$ and envy-free if $V_i(A_i) \ge V_i(A_j)$ for all $i, j$. The query
complexity of a protocol is the worst-case number of queries.

## Depends on

- [RWValuation](cake-cutting-and-the-robertson-webb-model/rwvaluation.md)
- [Atomless measure](../../MeasureTheory/measures/atomless-measures/is-atomless.md)
- [Eval](cake-cutting-and-the-robertson-webb-model/eval.md)
- [Cut](cake-cutting-and-the-robertson-webb-model/cut.md)
- [Least cut point](cake-cutting-and-the-robertson-webb-model/exists-unique-is-least-cut.md)
- [Is Proportional](cake-cutting-and-the-robertson-webb-model/is-proportional.md)
- [Is Envy Free](cake-cutting-and-the-robertson-webb-model/is-envy-free.md)

## Proof depends on

- [Least cut point for a piecewise constant density](cake-cutting-and-the-robertson-webb-model/exists-unique-is-least-cut-2.md)
- [Piecewise Constant Density](cake-cutting-and-the-robertson-webb-model/piecewise-constant-density.md)

## Expansion

- A protocol whose only access to valuations is through evaluation and cut queries, with worst-case query count as its complexity.
- Exact rational answers to [evaluation](cake-cutting-and-the-robertson-webb-model/exact-evaluation-queries-for-rational-densities.md) and [cut](cake-cutting-and-the-robertson-webb-model/exact-cut-queries-for-rational-densities.md) queries for rational piecewise-constant densities.

## Sources

- Ariel D. Procaccia, *Cake Cutting Algorithms*, CMU course documents, §§13.2 and 13.4 (not read; unverified).
- Tim Roughgarden, *CS269I Lecture #20: Fair Division*, Stanford University (2016), Definitions 1.1–1.2 (not read; unverified).
