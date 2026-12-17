# Almost everywhere convergence of radial decreasing convolutions

Let $1\le p\le\infty$, let $f\in L^p(\mathbb R^n)$ be real-valued, and let $K\in L^1(\mathbb R^n)$ be nonnegative with $K(y)$ a nonincreasing function of $|y|$. For $t>0$ put $K_t(y)=t^{-n}K(y/t)$. With Lebesgue measure, for almost every $x\in\mathbb R^n$,

$$
\lim_{t\downarrow0}(K_t*f)(x)=\|K\|_1 f(x),\qquad
(K_t*f)(x)=\int_{\mathbb R^n} K_t(y)f(x-y)\,dy.
$$

The multiplier is the kernel mass $\|K\|_1=\int_{\mathbb R^n}K(y)\,dy$; the kernel need not have mass one.

## Depends on

- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for real-valued integrable functions this is the signed Lebesgue integral.
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)

## Proof depends on


- [Mass and concentration of dilated integrable kernels](mass-and-concentration-of-dilated-integrable-kernels.md): mass conservation and the tail estimate control the error for a continuous compactly supported function, and the tail also controls bounded data after localization.
- [Maximal bound for radial decreasing convolutions](maximal-bound-for-radial-decreasing-convolutions.md): bounds the maximal convolution error by the centered maximal function of the approximation error.
- [Smooth compactly supported functions are dense in $L^p$](../../../lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): gives continuous compactly supported approximations in the finite-exponent spaces.
- [Weak type one bound for centered maximal averages](../../../../Analysis/harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/weak-type-one-bound-for-centered-maximal-averages.md)
- [Strong $L^p$ bound for centered maximal averages](../../../../Analysis/harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)
- [Concentric-ball localization for bounded convolution data](bounded-convolution-localization.md)

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.3, Theorem 3.14, p. 67 and proof, pp. 67–69](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=70); [§2.2, Theorems 2.17 and 2.22, pp. 43–44](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=46) for the maximal estimates.
