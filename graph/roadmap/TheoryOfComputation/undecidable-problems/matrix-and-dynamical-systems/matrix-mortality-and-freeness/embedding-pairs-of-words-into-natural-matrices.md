# Pairs of binary words embed into 3×3 natural matrices

An injective morphism carries the direct product of two free monoids into the multiplicative monoid of 3×3 matrices over the natural numbers.

**Lemma.** There exists an injective morphism from $\mathbb{W} \times \mathbb{W}$ to $\mathbb{N}^{3 \times 3}$, where $\mathbb{W} = \{0,1\}^*$.

The source builds it from the binary-value map $\beta$ with $\beta(0) = 0$, $\beta(1) = 1$ and $\beta(uv) = \beta(u) + 2^{|u|}\beta(v)$, which reads a word right to left as a binary numeral, and sends a pair $(u, v)$ to an upper triangular matrix whose diagonal carries the lengths as powers of two and whose remaining entries carry $\beta(u)$ and $\beta(v)$. An injective morphism preserves and reflects codes, so a set of pairs is a code exactly when its image is.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)

## Proof depends on

None.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Lemma 7.20 with its proof, which the source attributes to its references [40], [11] and [22].
