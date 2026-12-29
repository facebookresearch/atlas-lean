# Order-interval bounds and additivity for a real $L^p$ functional

Let $\mu$ be a positive Radon measure on $\mathbb R^n$, let $1\le p<\infty$, and let $L$ be a bounded real linear functional on $E=L^p(\mathbb R^n,\mu;\mathbb R)$. Inequalities between elements of $E$ hold $\mu$-almost everywhere. For $f\ge0$ in $E$ define

$$
 P(f)=\sup_{g\in E,\,0\le g\le f} L(g),\qquad
 N(f)=-\inf_{g\in E,\,0\le g\le f} L(g).
$$

For either $A=P$ or $A=N$, all $f,h\ge0$ in $E$, and all $t\ge0$,

$$
 0\le A(f)\le\|L\|\,\|f\|_p,\qquad
 A(f+h)=A(f)+A(h),\qquad A(tf)=tA(f).
$$

On this cone $L(f)=P(f)-N(f)$.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): bounds the values of the functional on the interval.
- [Monotonicity of the integral almost everywhere](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): domination on the interval gives the corresponding bound on the finite-exponent norms.
- [Splitting an order interval under addition in real $L^p$](lp-order-interval-splitting.md)
- [Reflection of an order interval in real $L^p$](lp-order-interval-reflection.md)

## Expansion

Use [Splitting an order interval under addition in real $L^p$](lp-order-interval-splitting.md) for cone additivity and [Reflection of an order interval in real $L^p$](lp-order-interval-reflection.md) for the change of variables in the cone identity. Supply the argument for the negative-part norm estimate, which Kinnunen leaves as an exercise in §5.1, proof of Theorem 5.2, step (11), [p. 121](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=124).

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118) (space and exponent); [proof, final step (11), pp. 120–122](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=123), especially [p. 121](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=124) (interval formulas, addition, nonnegative scaling and cone bounds). The negative-part bound is stated there with its parallel proof left as an exercise.
