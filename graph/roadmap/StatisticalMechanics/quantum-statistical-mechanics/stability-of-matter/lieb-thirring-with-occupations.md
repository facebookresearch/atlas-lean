# Lieb–Thirring inequality with fractional occupations

Let $K_3$ be the optimal constant for **finite** orthonormal families of scalar orbitals in $H^1(\mathbb R^3;\mathbb C)$, that is, the infimum over all nonempty such families of

$$
\frac{\sum_j\int_{\mathbb R^3}|\nabla u_j|^2}{\int_{\mathbb R^3}\left(\sum_j|u_j|^2\right)^{5/3}}.
$$

Orthonormality is in $L^2$, and $H^1$ means that the real and imaginary parts and their first weak derivatives are square integrable. Then $K_3>0$. For every finite or countably infinite orthonormal family of these orbitals and arbitrary real occupations $0\le n_j\le 1$,

$$
\sum_j n_j\int_{\mathbb R^3}|\nabla u_j(r)|^2\,dr
\ \ge\ K_3\int_{\mathbb R^3}\left(\sum_j n_j|u_j(r)|^2\right)^{5/3}dr.
$$

The nonnegative sums and integrals may be infinite. Zero occupations are allowed, with both sides zero if all occupations vanish.

## Depends on

- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): applied to both real components.

## Proof depends on

- [Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/lieb-thirring-kinetic.md): the finite smooth compactly supported case only.
- [Meyers–Serrin density theorem](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): smooth approximation in the passage to $H^1$; the approximants also need truncation and orthonormalization.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): integration over occupation thresholds in $[0,1]$.
- [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): interchange the spatial and threshold integrals.
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): passage from finite sums to a sequence.

## Sources

- R. L. Frank, [*The Lieb–Thirring inequalities: recent results and open problems*](https://arxiv.org/abs/2007.09326v1), survey, arXiv:2007.09326v1, §1.1, Theorem 1 and §1.3, Lemma 3 and its proof, with $d=3$.
