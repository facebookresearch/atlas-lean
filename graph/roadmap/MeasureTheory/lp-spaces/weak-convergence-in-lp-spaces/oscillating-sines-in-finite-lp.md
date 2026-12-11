# Weak convergence of oscillating sines in finite $L^p$

Let $I=(0,2\pi)$ with Lebesgue measure and set $f_j(x)=\sin(jx)$ for positive integers $j$. For every $1\le p<\infty$, the sequence converges weakly to zero in real $L^p(I)$, but for every $j$ its norm is

$$
\|f_j\|_{L^p(I)}=\left(\int_0^{2\pi}|\sin t|^p\,dt\right)^{1/p}>0.
$$

Thus the convergence is not in norm, and the norm of the weak limit is strictly less than the lower limit of the norms.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak topology and weak convergence](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/README.md)

## Proof sketch

For $1<p<\infty$, a bounded linear functional on $L^p(I)$ tests against some $g\in L^{p/(p-1)}(I)$. At $p=1$ the full dual tests against $g\in L^\infty(I)$. In both cases $g\in L^1(I)$ because $I$ has finite length. The interval Riemann–Lebesgue lemma gives $\int_I g(x)e^{-ijx}\,dx\to0$. Taking minus the imaginary part for real $g$ gives $\int_I g(x)f_j(x)\,dx\to0$, as required for weak convergence.

For the norm, substitute $t=jx$. The resulting integral is $j^{-1}\int_0^{2\pi j}|\sin t|^p\,dt$. Splitting it into $j$ periods cancels the factor $j^{-1}$, and the integral over one period is positive since $|\sin t|>0$ on $(0,\pi)$.

## Proof depends on

- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../duality-of-lp-spaces/dual-lp-interior.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Comparison of $L^p$ seminorms for $p \le q$](../inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Riemann–Lebesgue lemma on an interval](../../../Analysis/harmonic-analysis/fourier-series/riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md)

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.4, Example 5.19(1), p. 136](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=139); [Definition 5.17, conjugate-exponent tests, p. 135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=138).

## Related topics

- [Weak lower semicontinuity of the norm](../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
