# Ambient Gram bounds and finite-memory Gaussian precision

Let $d,m\ge1$ and $p\ge2$ be integers, $H,R>0$ and $\beta>m+p-2$. A finite Borel signal measure on $\mathbb R^d$ supported in a closed ball of radius $R$ and with all-centre closed-ball mass at most $Hr^\beta$ has a joint density after exact projection by $m$ independent standard Gaussian rows. The density with respect to the row law times Lebesgue label volume vanishes almost everywhere outside the projected support ellipsoid $y \in Az+A\overline B(0,R)$ for a support ball centred at $z$, and its $L^p$ norm is at most

$$
(2\pi)^{-m(p-1)/(2p)} H R^{\beta-m(1-1/p)}\left(\prod_{j=0}^{p-2}\left[1+3^j2^\beta\frac{m}{\beta-j-m}\right]\right)^{1/p}.
$$

## Idea

Small mass near affine planes controls the negative Gram-volume moment of independent copies of the signal. The resulting projection estimate and the common label support enter the sphere and cube block recurrences. The finite-stream bounds distinguish angular error from chord error and keep a guarantee at each fixed signal distinct from a probability averaged over a prior.

## Statements

- [Exact Gaussian projection density under ambient ball growth](exact-density.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Ambient ball growth bounds mass near an affine plane](ambient-affine-tube.md)
- [Inverse-distance moment from ambient ball growth](ambient-tube-inverse-moment.md)
- [Square root of the Gram determinant as a product of residual lengths](affine-gram-factorization.md)
- [A translated Gram–Schmidt residual equals an affine distance](gram-schmidt-affine-distance.md)
- [Inverse Gram-volume moment under bounded-support ball growth](ambient-inverse-gram-moment.md)
- [Dimension-scale bounds for the inverse Gram coefficients](dimension-scale-gram-coefficients.md)
- [Sharp smoothed Gaussian projection moment from a Gram bound](smoothed-projection-moment.md)
- [Completed-measure bounds for Gaussian projection tests](completed-projection-tests.md)
- [Joint $L^1$ convergence of Gaussian-smoothed labels](gaussian-smoothing-joint-l1.md)
- [The Gaussian kernel is a radial mixture of uniform ball densities](gaussian-uniform-ball-mixture.md)
- [Full-row-rank projections of spherical measures are absolutely continuous](full-row-rank-spherical-projection.md)
- [A pointwise Gaussian-smoothed density for every full-rank array](pointwise-gaussian-label-density.md)
- [A common finite-volume support for Gaussian projections of the unit ball](common-projected-unit-ball-support.md)
- [Local selection bound for weighted Gaussian projections](localized-gaussian-weighted-selection.md)
- [One Gaussian block propagates ambient growth on the sphere](sphere-weighted-gaussian-block.md)
- [One Gaussian block propagates local mass on the paired-coordinate cube](cube-weighted-gaussian-block.md)
- [Angular and chord success bounds for a finite Gaussian stream](sphere-ellipsoid-success.md)
- [Angular success at a finite horizon under the paired-coordinate cube prior](cube-prior-angular-success.md)
- [Exponential angular success bound under the uniform sphere prior](sphere-exponential-success.md)
- [A pointwise precision lower bound at quadratic memory](pointwise-quadratic-memory-precision.md)

## Sources

- [Original comparator statement, `MemoryPrecision.lean`, lines 771–807](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L771-L807).
- [Fixed-release `OAI.MemoryPrecision.main` and its component proofs](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/Main.lean#L59-L94).
- [Public comparator record for the fixed release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md).
- [*Memory and precision in noiseless Gaussian regression*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf) (accompanying preprint, 27 September 2026).
