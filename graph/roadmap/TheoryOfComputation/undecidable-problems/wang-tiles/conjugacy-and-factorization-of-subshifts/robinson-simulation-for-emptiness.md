# Robinson’s machine simulation for SFT emptiness

The construction used in the halting reduction starts with Robinson’s planar SFT $R_M$ for a Turing machine $M$. Its proof obligations are to specify the tile rules encoding the computation, to exclude tilings for a halting computation, and to construct a tiling for a nonhalting one. In the extension to $\mathbb Z^d$ with $d>2$, the rules require equal symbols at neighboring sites in each extra coordinate direction.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The halting problem](../../../computability/halting-problem-and-rice-s-theorem/halts.md)

## Proof depends on

None listed separately; this page describes the construction to be broken down.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §2, proof of Theorem 7 and footnote 1, p. 494 (Robinson’s SFT and its extension to higher dimensions).
