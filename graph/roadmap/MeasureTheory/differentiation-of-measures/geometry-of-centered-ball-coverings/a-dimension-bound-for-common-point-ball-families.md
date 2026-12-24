# A dimension bound for common-point ball families

There is a constant $N(n)$ depending only on the Euclidean dimension with the following property. Let $C_i=\{z\in\mathbb R^n:|z-x_i|\le r_i\}$, $1\le i\le k$, be finitely many closed balls of positive radii. Suppose some point belongs to every $C_i$, and $x_j\notin C_i$ for every pair $i\ne j$. Then $k\le N(n)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Separation of normalized Euclidean directions](separation-of-normalized-euclidean-directions.md): if $k>1$, translate a common point to zero. No center is zero, and for distinct indices $0<|x_i|\le r_i<|x_i-x_j|$. The normalized centers are separated by at least one; a singleton family needs no normalization.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the Euclidean unit sphere is compact.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): two points in the same open ball of radius one half are at distance strictly less than one.
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): finitely many such open balls cover the sphere, and each contains at most one normalized center.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, Lemma 4.5, p. 89; proof and (4.7), p. 90](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=92). The closed-ball setting is that of Theorem 4.2, p. 87. For comparison, pinned Mathlib [excludes satellite configurations in any finite-dimensional real normed space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean#L482-L501), with the [satellite hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L124-L134).
