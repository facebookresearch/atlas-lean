# Freeness for pairs of words decides the correspondence problem on Claus instances

An algorithm for freeness of $2k-1$ pairs of words would decide both the correspondence problem and its mixed modification for $k$ pairs.

A *Claus instance* here is the source's Definition 7.7: a pair of morphisms $\sigma, \tau : \Sigma^* \to \{0, 1, b, e, d\}^*$ with $b, e \in \Sigma$ such that $\sigma(a) \in \{d0, d1\}^+$ and $\tau(a) \in \{0d, 1d\}^+$ for every other letter $a$, while $\sigma(b) \in b\{d0, d1\}^*$, $\tau(b) \in bd\{0d, 1d\}^*$, $\sigma(e) \in \{d0, d1\}^*de$ and $\tau(e) \in \{0d, 1d\}^*e$. The *mixed modification* $\mathrm{MMPCP}$ is its Definition 7.10: one sequence of letters $a_1 \cdots a_n$ with $\sigma_1(a_1) \cdots \sigma_n(a_n) = \tau_1(a_1) \cdots \tau_n(a_n)$, where each $\sigma_i$ and each $\tau_i$ is $\sigma$ or $\tau$ and the two sequences of choices differ.

**Theorem.** Let $k$ be a positive integer. If $\mathrm{Free}(2k-1)[\mathbb{W} \times \mathbb{W}]$ is decidable, then both $\mathrm{PCP}(k)$ and $\mathrm{MMPCP}(k)$ are decidable on Claus instances.

The reduction takes the $2k$ pairs $s_a = (\sigma(a), a)$ and $t_a = (\tau(a), a)$, one of each per letter, replaces the four belonging to $b$ and $e$ by the three products $t_e s_b$, $s_e t_b$ and $t_e t_b$, which leaves $2k - 1$ elements, and recodes the result into $\mathbb{W} \times \mathbb{W}$.

## Depends on

- [The freeness problem for semigroups](the-freeness-problem-for-semigroups.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Proof depends on

None.

## Sources

- Julien Cassaigne and François Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3):355–399, 2012, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used and whose published numbering was not checked except where stated: Theorem 7.18 with its proof, Definition 7.7 for the Claus instances and Definition 7.10 for the mixed modification.
