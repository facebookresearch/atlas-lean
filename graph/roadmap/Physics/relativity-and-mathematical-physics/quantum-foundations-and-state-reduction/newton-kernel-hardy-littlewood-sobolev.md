# Hardy–Littlewood–Sobolev inequality for the Newton kernel

There is a finite constant $C>0$ such that for every pair of real functions
$f,g\in L^{6/5}(\mathbb R^3)$,

$$
\int_{\mathbb R^3}\int_{\mathbb R^3}
  \frac{|f(x)|\,|g(y)|}{|x-y|}\,dy\,dx
\le C\,\|f\|_{6/5}\,\|g\|_{6/5}.
$$

Here $|x-y|$ is Euclidean distance, the measures are Lebesgue measures and the
integrand is set to zero on the diagonal. The left side is a nonnegative
integral, so the bound includes absolute convergence.

## Depends on

- [Euclidean Riesz potential](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/euclidean-riesz-potential.md): the inner integral uses order two, without a normalizing factor.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Strong fractional integration for Riesz potentials](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/strong-lp-to-lq-bound-for-riesz-potentials.md): $n=3$, $\alpha=2$, $p=6/5$, $q=6$.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): pair $|f|$ with the potential of $|g|$.

## Expansion

Source check: verify the bilinear estimate for the Newton kernel with both exponents equal to $6/5$.

## Sources

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., American Mathematical Society (2001), Theorem 4.3, $n=3$, $\lambda=1$, both exponents $6/5$ (not read; unverified).
- V. Moroz and J. Van Schaftingen, *A guide to the Choquard equation*, Journal of Fixed Point Theory and Applications 19 (2017), Appendix A, (A.2) (not read; unverified).
