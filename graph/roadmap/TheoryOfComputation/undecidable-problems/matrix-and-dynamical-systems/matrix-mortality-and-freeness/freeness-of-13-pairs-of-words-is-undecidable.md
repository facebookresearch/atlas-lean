# Freeness of 13 pairs of words is undecidable

For every $k \ge 13$, no algorithm decides whether a given set of $k$ pairs of binary words is a code.

**Corollary.** For every integer $k \ge 13$, $\mathrm{Free}(k)[\mathbb{W} \times \mathbb{W}]$ is undecidable: there is no algorithm that, given $k$ elements of $\{0,1\}^* \times \{0,1\}^*$, decides whether they form a code.

The bound is $2 \cdot 7 - 1$: the correspondence problem is undecidable for $7$ pairs on Claus instances, and freeness for $2k-1$ pairs would decide it for $k$ pairs.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)

## Proof depends on

- [Freeness for pairs of words decides the correspondence problem on Claus instances](freeness-of-pairs-of-words-decides-correspondence.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)
- [Deciding freeness for more elements decides it for fewer](freeness-for-fewer-elements.md)

## Expansion

The step this breakdown does not settle: that the correspondence problem is undecidable for seven pairs **on Claus instances in the sense of the source's Definition 7.7**, which is its Corollary 7.9. The page linked above states undecidability for Claus instances in the sense of Halava, Harju and Hirvensalo, a different normal form, and the source's own Corollary 7.9 rests on its Theorem 7.8, which it states but whose full proof it leaves to an unpublished paper by its second author. A page for Corollary 7.9, relating the two forms, is what this corollary still needs. The mixed modification of the problem is undecidable on Claus instances with $7$ pairs as well (Halava, Harju and Hirvensalo).

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Corollary 7.19 with its proof, which combines Corollary 7.9, Theorem 7.18 and Proposition 7.1.
