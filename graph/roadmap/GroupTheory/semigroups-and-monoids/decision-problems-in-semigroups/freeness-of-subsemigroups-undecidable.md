# Freeness of finitely generated subsemigroups of F2 x F2 is undecidable

No algorithm decides whether a finite subset of the direct product $F_2 \times F_2$ of two free groups of rank two freely generates the subsemigroup it generates; this holds already for subsets of bounded size.

The freeness problem for a semigroup $S$ asks, given a finite set $X \subseteq S$, whether $X$ is a free basis of the subsemigroup it generates, that is, whether every element of that subsemigroup has a unique factorization as a product of elements of $X$.

**Theorem.** The freeness problem for finitely generated subsemigroups of $F_2 \times F_2$ is undecidable, and remains undecidable when the number of generators is bounded (Proposition 3.4 of the source).

The same proposition gives undecidability of freeness for finitely generated subsemigroups of the matrix monoid $\mathbb{N}^{3 \times 3}$ and of the direct product of free monoids $\{0,1\}^* \times \{0,1\}^*$, completing the original proof of Klarner, Birget and Satterfield for $3 \times 3$ matrices. Whether freeness of finitely generated subgroups of $F_2 \times F_2$ is decidable is left open in the source.

## Depends on


- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Word](word.md)
- [Is Free](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-free.md)
- [The freeness problem for semigroups](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/the-freeness-problem-for-semigroups.md)

## Proof depends on


- [Some finite Thue system has an undecidable word problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-eqv-gen.md)
- [Symmetric Post correspondence problem](../free-monoids-and-words/symmetric-post-correspondence.md)
- [Marked-word generators for a symmetric correspondence instance](../free-monoids-and-words/marked-word-generators-for-symmetric-pcp.md)
- [A correspondence solution gives two different generator factorizations](../free-monoids-and-words/correspondence-solution-gives-collision.md)
- [Fixed-length binary coding embeds a free monoid](../free-monoids-and-words/fixed-length-binary-word-embedding.md)

## Expansion

Proposition 2.1 reduces the word problem of a fixed finitely presented semigroup with undecidable word problem to bounded symmetric Post correspondence. The remaining steps are Floyd's reduction to the almost-symmetric instance, the proof that adjoining the reversals of the two marker pairs preserves solvability, and the bounded undecidability conclusion for every alphabet of size at least two. Keeping the presentation fixed bounds the number of pairs; fixed-length binary coding supplies the alphabet reduction.

The marked-word construction and the forward implication of Lemma 3.2 give two distinct generator factorizations from a correspondence solution. The converse still requires the matching-block argument that extracts a solution from a nontrivial relation using symmetry. Together with bounded symmetric undecidability, that converse gives bounded freeness undecidability in $\{0,1\}^*\times\{0,1,2,3\}^*$, since $k$ input pairs give at most $4k+1$ generators. Two-bit coding embeds the four-letter factor into the binary free monoid. The remaining transfer to $F_2\times F_2$ uses the embedding of the binary free monoid on the two free generators of $F_2$. The matrix-monoid conclusion separately uses the generator-preserving isomorphism of Lemma 3.1. None of these transfers settles the subgroup freeness question.

## Sources

- J.-C. Birget and A. L. Talambutsa, "The symmetric Post correspondence problem, and errata for the freeness problem for matrix semigroups", International Journal of Algebra and Computation 32 (2022), no. 6, 1261–1274, https://doi.org/10.1142/S0218196722500540; read in arXiv:2112.02408v2, whose numbering is used here (Propositions 2.1 and 3.4 of arXiv:2112.02408v2).
