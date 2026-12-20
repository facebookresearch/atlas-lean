# Inverse Gram-volume moment under bounded-support ball growth

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

For the product measure $\mu^{\otimes p}$ let $s_1,\ldots,s_p$ be its coordinate points, and form $V$ with columns $s_i-s_1$ for $2\le i\le p$. The columns are linearly independent for $\mu^{\otimes p}$-almost every tuple. Put $J_j=1+3^j2^\beta m/(\beta-j-m)$. The extended integral satisfies

$$
\int \left((\sqrt{\det(V^\top V)})^{-1}\right)^m\,d\mu^{\otimes p}
\le H^p R^{\beta p-m(p-1)}\prod_{j=0}^{p-2}J_j.
$$

The power of the inverse on the left is computed in the reals (with $0^{-1}=0$) before inclusion in the extended nonnegative reals. The measure is the unnormalized product, not the product of a normalized probability.

## Depends on

- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Leibniz formula for the matrix determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Inverse-distance moment from ambient ball growth](ambient-tube-inverse-moment.md)
- [Square root of the Gram determinant as a product of residual lengths](affine-gram-factorization.md)
- [A translated Gram–Schmidt residual equals an affine distance](gram-schmidt-affine-distance.md)

## Expansion

State the anchored replica bound and almost-everywhere independence of the translated differences before averaging the anchor. Record the lower-integral identity from the product of the anchor measure with the finite product of replica measures to the iterated integral, and the total-mass bound used for the anchor. These are the `replica_integral_exact`, `ae_joint_replica_independent`, and `joint_replica_integral_exact` steps in `AmbientGram.lean`, lines 380–444 and 454–520. Neither swapping two iterated integrals nor a Bochner product formula states this nonnegative identity.

## Sources

- [Precisely the real-inverse integrand](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L31-L39)
- [Single-anchor integration and nondegeneracy](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L380-L444)
- [Product almost-everywhere independence and joint inverse moment](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L454-L520)
- [Application at the selected order $p-1$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L630-L653)
- [Proposition 3.2, pp. 8–9, (14) and the null-rank convention](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=8) (accompanying preprint, 27 September 2026).
