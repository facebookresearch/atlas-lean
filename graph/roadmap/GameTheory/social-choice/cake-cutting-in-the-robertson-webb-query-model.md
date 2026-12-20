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

- Define a protocol in the Robertson–Webb query model: a cake-cutting algorithm that obtains information about the valuations only through the queries $\mathrm{eval}_i$ and $\mathrm{cut}_i$, with its complexity measured by the number of queries it makes (Procaccia, 2016, Section 13.4).
- Prove that for a [piecewise constant density](cake-cutting-and-the-robertson-webb-model/piecewise-constant-density.md) whose interval endpoints and heights are rational, an evaluation query with rational endpoints and a cut query with rational start and rational target have rational answers (not covered in Procaccia, 2016, Section 13.5.1).
- Statement prerequisite: valuations with piecewise-constant densities given by rational breakpoints and rational
  nonnegative densities, as a finite representation on which queries with rational arguments are answered exactly: an
  evaluation with rational endpoints is a finite sum of products of rational lengths and densities, and a cut with rational
  start $x$ and rational target $\alpha$ returns the least point reaching $\alpha$, which is rational (for $\alpha = 0$ it is
  $x$; across a zero-density stretch it is the left end of that stretch).

## Sources

- Cake Cutting Algorithms — Ariel D. Procaccia (CMU course docs). <http://www.cs.cmu.edu/~arielpro/15896s16/docs/paper10.pdf> Sections 13.2 (the model: normalization, divisibility, nonnegativity) and 13.4 (Robertson–Webb queries).
- CS269I Lecture #20: Fair Division — Tim Roughgarden, Stanford University (2016). <http://theory.stanford.edu/~tim/f16/l/l20.pdf> Definitions 1.1–1.2.
