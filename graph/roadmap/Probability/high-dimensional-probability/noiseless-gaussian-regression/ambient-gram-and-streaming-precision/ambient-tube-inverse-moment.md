# Inverse-distance moment from ambient ball growth

Let $d,m\ge1$ be integers and $L$ a nonempty affine $j$-plane in $\mathbb R^d$. Fix $H,R>0$ and $\beta>j+m$. Let $\mu$ be a finite Borel measure supported in $\overline B(z,R)$ and satisfying $\mu(\overline B(x,r))\le H r^\beta$ for all ambient centres $x$ and all $r>0$. Write

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m}.
$$

Then $\operatorname{dist}(x,L)>0$ for $\mu$-almost every $x$, and the nonnegative extended integral satisfies

$$
\int \operatorname{dist}(x,L)^{-m}\,d\mu(x)\le J_j H R^{\beta-m}.
$$

Here the inverse is in the extended nonnegative reals; at zero its value is $+\infty$.

## Depends on

- [Ambient closed-ball growth of a finite measure](ambient-ball-growth.md)

## Proof depends on

- [Ambient ball growth bounds mass near an affine plane](ambient-affine-tube.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Sources

- [Definition of the coefficient and ambient growth](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L20-L29)
- [Normalized tube-to-inverse-moment estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L126-L168)
- [Mass bound, scaled tube estimate and `ambient_inverse_moment`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L273-L333)
- [Proposition 3.2, p. 8, (13), and the layer-cake calculation under its stated parameter restrictions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=8) (accompanying preprint, 27 September 2026).
