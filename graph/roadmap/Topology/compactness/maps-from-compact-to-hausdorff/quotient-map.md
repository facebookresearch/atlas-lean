# A continuous surjection from a compact space to a Hausdorff space is quotient

Let $X$ be compact, $Y$ Hausdorff, and $f:X\to Y$ a continuous surjection. Then $f$ is a [quotient map](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-map-topological.md): a subset $V\subseteq Y$ is open if and only if $f^{-1}(V)$ is open in $X$. Distinct points of $X$ may have the same image.

## Proof

For the reverse direction, apply [closedness of $f$](closed-map.md) to $X\setminus f^{-1}(V)$. Its image is $Y\setminus V$ because $f$ is onto.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, proof of Theorem 26.6 (closedness of the map). For the theorem statement, see [Gardner, §26, p. 6](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=6).
- Munkres, §22, note following the definitions of open and closed maps: a continuous surjective closed map is quotient. See [Gardner, §22, p. 2](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-22.pdf#page=2).
- [`Topology.IsQuotientMap.of_surjective_continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L689 "Topology.IsQuotientMap.of_surjective_continuous"), quotient-map conclusion for a surjection.
