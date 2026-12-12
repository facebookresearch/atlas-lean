# Freeness for pairs of words decides the correspondence problem on Claus instances

An algorithm for freeness of $2k-1$ pairs of words would decide both the correspondence problem and its mixed modification for $k$ pairs.

**Theorem.** Let $k$ be a positive integer. If $\mathrm{Free}(2k-1)[\mathbb{W} \times \mathbb{W}]$ is decidable, then both $\mathrm{PCP}(k)$ and $\mathrm{MMPCP}(k)$ are decidable on Claus instances, where $\mathrm{MMPCP}$ is the mixed modification of the [correspondence problem](../../post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md), in which the two sides may use different index sequences.

The reduction sends a Claus instance $(\Sigma, \sigma, \tau)$ to the set of pairs $s_w = (\sigma(w), w)$ for the words $w$ it prescribes.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Proof depends on

None.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Theorem 7.18 with its proof, and Definition 7.7 for the Claus instances it uses.
