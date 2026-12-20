# Exact weak tail of the critical inverse power

Let $n\ge1$ and let $f(x)=|x|^{-n}$ for $x\in\mathbb R^n\setminus\{0\}$, with $f(0)=0$. Write $|A|$ for Lebesgue measure and $\omega_n=|B(0,1)|$ for the volume of the open Euclidean unit ball. Then

$$
\lambda\,|\{x:|f(x)|>\lambda\}|=\omega_n\qquad(\lambda>0),
\qquad \int_{B(0,1)} |f(x)|\,dx=+\infty.
$$

Thus the least constant $C$ in the weak $L^1$ bound $|\{|f|>\lambda\}|\le C/\lambda$ is exactly $\omega_n$, yet $f$ is not locally integrable at the origin. This witnesses the strict inclusion $L^1(\mathbb R^n)\subsetneq L^{1,\infty}(\mathbb R^n)$, where a measurable function $g$ belongs to the space on the right if one finite constant $C\ge0$ satisfies $|\{x:|g(x)|>\lambda\}|\le C/\lambda$ for all $\lambda>0$.

## Depends on

- [Volume of the unit ball](../../../Analysis/partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md): the normalization is the volume of a ball for the Euclidean norm.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the strict threshold gives an open ball with its center removed for the chosen representative.
- [Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md): the unit-ball integral is the nonnegative extended integral, which can equal $+\infty$.
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof sketch

For each $\lambda>0$, the strict superlevel set is $B(0,\lambda^{-1/n})\setminus\{0\}$. Dilation by $r>0$ multiplies volume by $r^n$, and removing the origin does not change it. This gives the exact tail, not just an upper bound.

To test strong integrability, put $A_j=B(0,2^{-j})\setminus B(0,2^{-j-1})$ for $j=0,1,\ldots$. On $A_j$ one has $f\ge2^{jn}$, while $|A_j|=\omega_n 2^{-jn}(1-2^{-n})$. Each disjoint shell therefore contributes at least $\omega_n(1-2^{-n})>0$ to the integral. The lower bound on the first $N$ shells grows without bound as $N\to\infty$; discarding finitely many outer shells gives the same divergence in every neighborhood of the origin.

For comparison, if $g\in L^1$, then integrating $\lambda\mathbf1_{\{|g|>\lambda\}}\le |g|$ gives the usual Chebyshev upper bound with $C=\|g\|_1$. The function $f$ shows why the existence of a finite $C$ does not imply the converse.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): apply the dilation to the unit ball, with Jacobian determinant $r^n$.
- [Monotonicity of the integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): integrate the shell lower bounds and the superlevel indicator bound for an integrable function.
- [Atomless measures have null singletons](../../measures/atomless-measures/null-singleton-class.md): since $n\ge1$, the origin is Lebesgue-null. Its removal changes neither the ball volume nor the integral.
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrate the constant lower bound on each dyadic shell. For the forward inclusion, integrating $\lambda\mathbf1_{\{|g|>\lambda\}}\le |g|$ gives the same constant $\|g\|_1$ for every threshold.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.2, Definition 2.13 and Remarks 2.14(1–2), p. 40](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=43); [§1.1, Example 1.3, dyadic annulus test, p. 2](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=5). The notation $L^{1,\infty}$ is given in Remark 2.14(3) on the same page.

## Related topics

- [Layer-cake formula for powers](../../integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
