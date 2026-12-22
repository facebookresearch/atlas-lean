# Dilations and similarities

Let $X$ and $Y$ be extended pseudometric spaces: distances may be infinite and distinct points may have distance zero. A dilation is a function $f:X\to Y$ for which there exists a finite real $r>0$ such that $d_Y(f(x),f(y))=r\,d_X(x,y)$ for every pair of points. The factor need not be unique if all distances in $X$ are zero or infinite; the data require its existence, not a chosen value.

## Idea

A single factor must work for every pair. If one finite, positive distance doubles while another finite, positive distance triples, the map cannot be a dilation. In contrast, zero and infinite distances cannot distinguish factors: every finite positive factor preserves both.

## Statements

- [A map scaling every extended distance by one positive factor (`Dilation`)](a-map-with-a-common-distance-factor.md)
- [Distances under a similarity transformation](dist-smul-linear-isometry-add.md) — Computes the common distance factor for a scaled linear isometry followed by a translation.
- [Rigid motions preserve pairwise distances](congruent-linear-isometry-add.md) — Specializes the calculation to a rigid motion, with no change of scale.
- [Similarity transformations give similar families](similar-smul-linear-isometry-add.md) — Passes from a nonzero scaling map to similarity of the indexed families it relates.
- [A similarity transformation is a congruence exactly at scale one](congruent-smul-linear-isometry-add-iff.md) — Detects when the rescaling preserves all distances, assuming the family contains two distinct points.

## In Mathlib

- [A bijection that scales extended distances](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/DilationEquiv.lean#L46 "DilationEquiv")
- [Similarity as proportionality of pairwise distances in indexed families](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Similarity.lean#L42 "Similar")
