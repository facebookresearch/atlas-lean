# Ambient ball growth bounds mass near an affine plane

Let $E$ be a finite-dimensional real inner-product space with its Borel sigma-algebra, and let $\mu$ be a measure on $E$, not assumed finite. Fix $z\in E$, $R>0$, and real numbers $H,\beta$. Suppose $\operatorname{supp}\mu\subseteq\overline B(z,R)$ and, for every $x\in E$ and $r>0$, $\mu(\overline B(x,r))\le\max\{0,Hr^\beta\}$. For any nonempty affine subspace $L$ of dimension $j$ and any $0<t\le R$,

$$
\mu\{x:\operatorname{dist}(x,L)\le t\}\le \max\{0,3^j 2^\beta H R^j t^{\beta-j}\}.
$$

Both real upper bounds are embedded in the extended nonnegative reals. The balls and tube include their boundaries. Both $E$ and $L$ may have dimension zero, and $H$ need not be positive.

## Depends on

- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Finite dimensionality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Expansion

State the affine projected-net cover of the tube inside the support ball by closed balls of radius $2t$ with at most $(3R/t)^j$ centers. Include contraction of the orthogonal projection to the direction space and the affine translation and distance-to-projection identities. This is the `affine_tube_cover_radius` input in `AmbientGram.lean`, lines 174–223 and 245–257, not just a volumetric net of a Euclidean ball.

## Sources

- [Affine projected net with covering radius $2t$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L174-L223)
- [The affine tube bound `ambient_tube`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L231-L270)
- [Proposition 3.2, p. 8, (12) and the projected net argument; there $j\le p-2$ and $\beta>m+p-2$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=8) (accompanying preprint, 27 September 2026).
