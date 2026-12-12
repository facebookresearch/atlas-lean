# Freeness of 13 natural 3×3 matrices is undecidable

For every $k \ge 13$, no algorithm decides whether a given set of $k$ matrices of size $3 \times 3$ with natural-number entries is a code.

**Corollary.** For every integer $k \ge 13$, $\mathrm{Free}(k)[\mathbb{N}^{3 \times 3}]$ is undecidable: there is no algorithm that, given $k$ matrices in $\mathbb{N}^{3 \times 3}$, decides whether they form a code.

The same holds for $k$ pairs of binary words, and the matrix case follows from it through an injective morphism. For a single rational matrix freeness is decidable in polynomial time.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Freeness of 13 pairs of words is undecidable](freeness-of-13-pairs-of-words-is-undecidable.md)
- [Pairs of binary words embed into 3×3 natural matrices](embedding-pairs-of-words-into-natural-matrices.md)

## Expansion

In higher dimension fewer matrices suffice: the source's Corollary 8.3, which its published version numbers 8.6, states that $\mathrm{Free}(7+h)[\mathbb{N}^{6 \times 6}]$, $\mathrm{Free}(5+h)[\mathbb{N}^{9 \times 9}]$, $\mathrm{Free}(4+h)[\mathbb{N}^{12 \times 12}]$, $\mathrm{Free}(3+h)[\mathbb{N}^{18 \times 18}]$ and $\mathrm{Free}(2+h)[\mathbb{N}^{36 \times 36}]$ are undecidable for every $h \in \mathbb{N}$; it follows from this corollary and the dimension-trading theorem, and deserves its own page.

Two steps behind the reduction are also unstated here: that accessibility in semi-Thue systems with three rules is undecidable, which the source takes from Matiyasevich and Sénizergues, and that the mixed modification of the correspondence problem is undecidable on Claus instances with seven pairs, which it takes from Halava, Harju and Hirvensalo. The Claus instances of the source's Definition 7.7 should also be related to the form used on the correspondence page linked above.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Corollary 7.22, with Corollary 7.19 and Lemma 7.20 behind it, and Corollary 8.3, which the published version, read in its open-access copy at <https://www.numdam.org/item/10.1051/ita/2012010.pdf>, numbers Corollary 8.6; Theorem 3.13 and Section 2 for the small cases.
