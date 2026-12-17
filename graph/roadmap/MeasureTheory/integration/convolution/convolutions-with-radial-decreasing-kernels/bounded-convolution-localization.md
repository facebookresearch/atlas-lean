# Concentric-ball localization for bounded convolution data

Let $n$ be a positive integer and work on $\mathbb R^n$ with Lebesgue measure. Write $B(0,s)=\{x\in\mathbb R^n:|x|<s\}$ for $s>0$, where $|x|$ is the Euclidean norm. Let $f\in L^\infty(\mathbb R^n)$ be real-valued and let $K\in L^1(\mathbb R^n)$ be nonnegative and radial nonincreasing, meaning that $K(y)\le K(z)$ whenever $|z|\le|y|$. For $t>0$, put $K_t(y)=t^{-n}K(y/t)$ and write $(K_t*g)(x)=\int_{\mathbb R^n}K_t(y)g(x-y)\,dy$ for real-valued $g\in L^\infty(\mathbb R^n)$; this integral is absolutely convergent for every $x$. Fix $r>0$ and let $f_r$ equal $f$ on $B(0,r+1)$ and zero outside. This truncation is integrable and agrees with $f$ on $B(0,r)$. For every $t>0$ and every $x\in B(0,r)$,

$$
\bigl|(K_t*(f-f_r))(x)\bigr|\le \|f-f_r\|_\infty\int_{\mathbb R^n\setminus B(0,1)}K_t(y)\,dy.
$$

Here $\|h\|_\infty$ is the infimum of the bounds $M\ge0$ for which $|h|\le M$ Lebesgue-almost everywhere. The right-hand side tends to zero as $t\downarrow0$, uniformly in $x\in B(0,r)$.

## Depends on

- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)

## Proof depends on

- [Mass and concentration of dilated integrable kernels](mass-and-concentration-of-dilated-integrable-kernels.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Department of Mathematics, Aalto University (2026), §3.3, proof of Theorem 3.14, case p = ∞, p. 69. https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=72
