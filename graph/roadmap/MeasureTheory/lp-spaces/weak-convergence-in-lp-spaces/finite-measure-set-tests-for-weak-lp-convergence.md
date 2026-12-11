# Finite-measure set tests for weak $L^p$ convergence

Fix $1<p<\infty$ and let $f,f_1,f_2,\ldots$ be real functions in $L^p(\mathbb R^n)$ for Lebesgue measure. Then $f_j\rightharpoonup f$ in $L^p(\mathbb R^n)$ if and only if both of the following hold:

1. $\sup_j\|f_j\|_{L^p(\mathbb R^n)}<\infty$.
2. For every Lebesgue-measurable $A\subseteq\mathbb R^n$ with $|A|<\infty$, the integrals satisfy $\lim_{j\to\infty}\int_A f_j(x)\,dx=\int_A f(x)\,dx$.

Here weak convergence means convergence against every continuous real linear functional. The sets used to test it need not be bounded.

## Depends on

- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak topology and weak convergence](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/README.md)
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Weakly convergent sequences are norm-bounded](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-forall-tendsto.md): weak convergence gives the required common norm bound.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../duality-of-lp-spaces/dual-lp-interior.md): the dual tests are precisely pairings with functions in the conjugate space, including indicators of sets of finite measure.
- [Simple functions are dense in $L^p$](../density-of-simple-functions-in-lp/lp-simple-functions-dense.md): finite linear combinations of the test indicators are dense in that space.
- [Hölder's inequality for functions with values in $[0, \infty]$](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): if $p' = p/(p-1)$, replacing a dual test $g$ by a simple test $s$ changes the error pairing by at most $(\sup_j\|f_j\|_p+\|f\|_p)\|g-s\|_{p'}$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.4, Corollary 5.28, p. 142](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=145), finite-exponent case; [Definition 5.17 and the Lebesgue-measure convention, p. 135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=138), and [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118).
