# Decipherability of two-sided directed figure codes is undecidable

No algorithm decides whether a given finite two-sided family of directed figures forms a uniquely, multiset, set or numerically decipherable code.

**Theorem (Moczurad).** Let $\Sigma$ be a finite nonempty alphabet, and catenate [directed figures](directed-figures-and-decipherable-directed-figur.md) over $\Sigma$ without merging. No algorithm decides, for every two-sided code $X$ over $\Sigma$, whether $X$ is a uniquely decipherable (UD) code. Likewise no algorithm decides this for multiset decipherable (MSD), for set decipherable (SD) or for numerically decipherable (ND) codes.

Here a code is a finite nonempty set of nonempty directed figures, taken up to translation, and an algorithm is a [multi-stack machine deciding a predicate](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) under a coding of codes by natural numbers that is computable in both directions: the number of a code is computable from the code, and from a number one can compute whether it is the number of a code and, if it is, of which code. The algorithm only has to answer correctly on two-sided codes.

## Depends on

- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem over two letters with nonempty words is undecidable](../../post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [The hooked-square encoding of the Post correspondence problem is correct](hooked-square-encoding-is-correct.md)
- [A hooked-square encoding of the Post correspondence problem for numerical decipherability](encoding-for-numerical-decipherability.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Remarks

The source's claims beyond the statement above. For one-sided codes all four kinds of decipherability are decidable, both without merging and with an associative merging function (Theorem 2, p. 7), and without merging they are decidable for two-sided codes whose translation vectors are parallel (Theorem 3, p. 11). Under an associative merging function $m$, no two-sided code is an ND $m$-code, hence none is an MSD or UD $m$-code (Theorem 1, p. 6), while the source leaves open whether being an SD $m$-code is decidable for two-sided codes (Sections 4.3 and 5, p. 27). The codes built in the proof for UD, MSD and SD have all their translation vectors in a closed half-plane bounded by a line through the origin, and the source adds that ND codes can be built within such a half-plane as well, with more complicated figures (p. 24). The undecidability of unique decipherability for two-sided codes was proved earlier by Kolarz, as the source recalls (Proposition 6, p. 17).

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: Theorem 4 (Section 4.2, p. 17) with its proof (pp. 17–24), Theorems 1, 2 and 3 (pp. 6, 7 and 11), Proposition 6 (p. 17), and the summary table and final remarks (Sections 4.3 and 5, p. 27).
