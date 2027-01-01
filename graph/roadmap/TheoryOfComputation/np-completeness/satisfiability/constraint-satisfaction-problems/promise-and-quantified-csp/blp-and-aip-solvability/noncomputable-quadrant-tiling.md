# A tile system with no computable quadrant tiling, as a statement

This is the statement that there is a finite tile system $\mathbb T$ for the quadrant $\Gamma$ with an origin constraint such that $\Gamma\to\mathbb T$, but no homomorphism $\Gamma\to\mathbb T$ is computable. Thus it states that a valid tiling exists, yet that for every valid tiling there is no machine that returns its tile at every input position $(i,j)$, with the two positive coordinates written in decimal. This concerns a single tile system, not a procedure faced with an unknown system. This is a result of Larrauri (arXiv:2504.04639) (not read; unverified).

## Depends on

- [Undecidability of tiling the quadrant with an origin constraint, as a statement](seeded-quadrant-tiling.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability; a function with values in a finite set is computable
  when each of the predicates $\tau(i, j) = t$ is decidable

## Proof depends on

- [Tilings of the quadrant with an origin tile encode the infinite runs of a Turing machine](../../../../../undecidable-problems/wang-tiles/quadrant-tiling/seeded-quadrant-tilings-encode-infinite-runs.md)
- [Existence of a recursively inseparable enumerable pair](../../../../../../Logic/model-theory/undecidable-theories/essentially-undecidable-theories/recursively-inseparable-enumerable-pairs.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Proposition 4.2(3), §5 (encoding) and Appendix A.2 (quadrant version).
- William Hanf, “Nonrecursive Tilings of the Plane. I,” *Journal of Symbolic Logic* 39 (1974), 283–285 (the plane version).
- The proof is derived here.
