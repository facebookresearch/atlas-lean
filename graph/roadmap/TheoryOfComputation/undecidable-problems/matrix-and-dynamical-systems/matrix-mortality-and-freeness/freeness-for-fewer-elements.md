# Deciding freeness for more elements decides it for fewer

Padding a set of pairs of words with the images of a code lets an algorithm for larger sets answer for smaller ones.

**Proposition.** Let $k_0$ be a positive integer. If $\mathrm{Free}(k_0)[\mathbb{W} \times \mathbb{W}]$ is decidable, then $\mathrm{Free}(k)[\mathbb{W} \times \mathbb{W}]$ is decidable for every $k \in \{1, \ldots, k_0\}$, where $\mathbb{W} = \{0,1\}^*$ and $\mathrm{Free}(k)$ is the [freeness problem](the-freeness-problem-for-semigroups.md) for $k$-element subsets.

So undecidability travels the other way: once $\mathrm{Free}(k_0)$ is undecidable, so is $\mathrm{Free}(k)$ for every $k \ge k_0$.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)

## Proof depends on

None.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Proposition 7.1 with its proof.
