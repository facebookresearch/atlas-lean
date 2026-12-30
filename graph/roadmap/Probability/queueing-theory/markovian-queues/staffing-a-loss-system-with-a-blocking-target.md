# Staffing a loss system with a blocking target

Let $a = \lambda/\mu > 0$ and let $B(c, a) = (a^c/c!)/\sum_{k \le c} a^k/k!$ be the Erlang-B value. Then $1/B(c, a) = \sum_{j=0}^{c} \frac{c!}{(c-j)!}\,a^{-j}$, so $B(c, a)$ is strictly decreasing in $c$ and tends to $0$. Consequently, for a finite nonempty set $C$ of allowed server counts, a target $0 \le \varepsilon \le 1$ and a cost $\kappa c$ with $\kappa > 0$: the set $\{c \in C : B(c, a) \le \varepsilon\}$ is either empty, in which case the staffing problem is infeasible, or consists of all allowed $c$ from its least element $c^*$ on, and $c^*$ is the unique optimal staffing level. For $a = 0$, $B(0, 0) = 1$ and $B(c, 0) = 0$ for $c \ge 1$.

## Depends on

- [Erlang's loss formula](erlang-loss-formula.md)
- [Factorial of a natural number](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Convergence to a real limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)

## Proof depends on

- [Reversing a finite sum](../../../Algebra/big-operators/sum-range-reflect.md)
- [Splitting a factorial at a falling factorial](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/factorial-mul-desc-factorial.md)
- [Monotonicity of falling factorials](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/desc-factorial-le.md)
- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Last term of a sum over a range](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Successor criterion for antitone sequences](../../../Order/ordered-sets/monotone-functions-maxima-and-minima/monotone-sequences/antitone-nat-iff-succ-le.md)
- [A constant divided by the index tends to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-const-div-at-top-nhds-zero-nat.md)
- [Squeeze theorem for limits in an order topology](../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)
- [Every nonempty set of natural numbers has a least element](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md)
- [Stationarity of the Erlang loss distribution and the Erlang-B recursion](stationary-law-of-the-erlang-loss-system.md)

## Expansion

Verify the reciprocal identity, strict decrease, zero limit and the general
staffing rule for finite sets of allowed counts against a primary source or a
checked library proof.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf#page=115), Eindhoven University of Technology, 26 March 2015, §11.2, Example 11.2.1 and (11.2), p. 115, for the loss formula; §11.3, (11.3), p. 116, for the recursion and initial value; §11.5, Exercises 75 and 77(iii), p. 118, for examples of blocking targets.
- ATLAS, [`ProbabilityTheory.erlang_loss_stationarity`](https://github.com/facebookresearch/atlas-lean/blob/ee36c8cc25e288d0cbdaa047ff7e9624ff024df4/library/MathlibExt/Probability/Queueing/ErlangStationarity.lean#L89-L105), for the zero-load values.
