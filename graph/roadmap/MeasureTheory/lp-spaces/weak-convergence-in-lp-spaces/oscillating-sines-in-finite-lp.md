# Weak convergence of oscillating sines in finite $L^p$

Let $I=(0,2\pi)$ with Lebesgue measure and set $f_j(x)=\sin(jx)$ for positive integers $j$. For every $1\le p<\infty$, the sequence converges weakly to zero in real $L^p(I)$, but for every $j$ its norm is

$$
\|f_j\|_{L^p(I)}=\left(\int_0^{2\pi}|\sin t|^p\,dt\right)^{1/p}>0.
$$

Thus the convergence is not in norm, and the norm of the weak limit is strictly less than the lower limit of the norms.

## Depends on

- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../duality-of-lp-spaces/dual-lp-interior.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Comparison of $L^p$ seminorms for $p \le q$](../inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Riemann–Lebesgue lemma on an interval](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md)
- [Convergence under every functional gives weak convergence](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-of-forall-tendsto.md): the dual integral tests cover every continuous real linear functional, including at $p=1$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.4, Example 5.19(1), p. 136](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=139); [Definition 5.17, conjugate-exponent tests, p. 135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=138). Example 5.19(1) states the weak limit, a common positive norm $c(p)$ and the strict liminf inequality without giving a proof. Its norm constant is $\|f_1\|_p$ by taking $j=1$.

## Related topics

- [Weak lower semicontinuity of the norm](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
