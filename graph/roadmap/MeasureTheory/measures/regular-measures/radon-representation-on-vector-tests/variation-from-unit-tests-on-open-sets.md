# Variation measure from unit tests on open sets

Let $L$ be a locally bounded real linear functional on $C_c(\mathbb R^n;\mathbb R^m)$, where $n,m\ge1$. For each open $U\subseteq\mathbb R^n$ take

$$
 V(U)=\sup\{L(g):g\in C_c(\mathbb R^n;\mathbb R^m),\ \|g\|_\infty\le1,\ \operatorname{supp}g\subseteq U\}.
$$

For any subset $A\subseteq\mathbb R^n$ put $\mu^*(A)=\inf\{V(U):A\subseteq U,\ U\text{ open}\}$. This is a Borel regular outer measure finite on compact sets; its restriction $\mu$ to Borel sets is a positive Radon measure. On every open $U$, $\mu(U)=V(U)$, which can be infinite when $U$ is unbounded.

## Depends on

- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Metric outer measure](../../../geometric-measure-theory/hausdorff-measure/metric-outer-measure/is-metric.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../../../../Analysis/distributions/test-function-partition-of-unity.md): split a unit vector test on an open cover of its compact support; each localized test still has norm at most one.
- [Borel sets are Carathéodory measurable for a metric outer measure](../../../geometric-measure-theory/hausdorff-measure/borel-sets-and-metric-outer-measures/borel-le-caratheodory.md): tests with separated supports can be added without exceeding the unit bound. The resulting metric additivity of the outer measure yields Borel measurability.

## Expansion

Attach the verification of metric additivity and Borel regularity for the open-set envelope in steps (2–3) of Kinnunen’s Theorem 5.6.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.2, Theorem 5.6, proof step (1), pp. 124–125](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=127), [steps (2–3), pp. 125–126](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=128); [§4.1, Definition 4.1, p. 86](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=89) (Radon outer measure).
