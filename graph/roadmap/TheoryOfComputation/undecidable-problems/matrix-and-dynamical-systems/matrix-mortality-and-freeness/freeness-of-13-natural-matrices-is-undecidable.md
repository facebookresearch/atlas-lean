# Freeness of 13 natural 3×3 matrices is undecidable

For every $k \ge 13$, no algorithm decides whether a given set of $k$ matrices of size $3 \times 3$ with natural-number entries is a code.

**Corollary.** For every integer $k \ge 13$, $\mathrm{Free}(k)[\mathbb{N}^{3 \times 3}]$ is undecidable: there is no algorithm that, given $k$ matrices in $\mathbb{N}^{3 \times 3}$, decides whether they form a code.

The same holds for $k$ pairs of binary words, and the matrix case follows from it through an injective morphism. For a single rational matrix freeness is decidable in polynomial time, and over $\mathbb Q$ or $\mathbb Z$ the decidability of $\mathrm{Free}(k)$ is the same (Theorem 3.13).

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Freeness of 13 pairs of words is undecidable](freeness-of-13-pairs-of-words-is-undecidable.md)
- [A faithful 3 × 3 matrix representation of word pairs](word-pair-matrices.md)
- The source's Theorem 7.21: a computable injective morphism from one semigroup to another gives a one-one reduction from $\mathrm{Free}(k)$ for the first to $\mathrm{Free}(k)$ for the second, which is what turns the embedding into the corollary. It has no page yet.

## Expansion

The gap this breakdown leaves is on the page for the undecidability for pairs of words: the source's Corollary 7.9, that the correspondence problem is undecidable for seven pairs on Claus instances in the sense of its Definition 7.7, has no page, and the Claus page in the graph uses a different normal form. A page for the source's Theorem 7.21, which carries freeness along an injective morphism, is also missing, and is listed as a prose prerequisite above.

A good expansion also adds a page for the source's Corollary 8.3, which its published version numbers 8.6 and which gives the undecidability in higher dimension with fewer matrices; it follows from this corollary and the dimension-trading theorem.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Corollary 7.22, with Corollary 7.19 and Lemma 7.20 behind it, and Corollary 8.3, which the published version, read in its open-access copy at <https://www.numdam.org/item/10.1051/ita/2012010.pdf>, numbers Corollary 8.6; Theorem 3.13 and Section 2 for the small cases.
