# The word problem is uniformly solvable for finite presentations of automatic groups

One algorithm decides, for every finite presentation of an automatic group and every word in its generators, whether the word represents the identity.

**Theorem.** There is an algorithm, a [multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), that, given a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $P = \langle A \mid R \rangle$ of an [automatic group](../../free-groups/automorphisms-of-free-groups/automaticity-of-automorphism-groups-of-free-grou/is-automatic-group.md) and a word $w$ in $A^{\pm 1}$, decides whether $w$ represents the identity of the group presented by $P$. A finite presentation $\langle A \mid R \rangle$ is given with $A = \{a_1, \dots, a_k\}$ and $R$ as a finite list of words, a word being a finite list of pairs $(i, \varepsilon)$ with $1 \le i \le k$ and $\varepsilon \in \{1, -1\}$, standing for $a_i^{\varepsilon}$. On presentations of groups that are not automatic it may behave arbitrarily.

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Automatic group](../../free-groups/automorphisms-of-free-groups/automaticity-of-automorphism-groups-of-free-grou/is-automatic-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source states this for automatic and for biautomatic groups, citing Epstein et al., pp. 32 and 112, and gives no proof (Section 4, p. 5). A good expansion states its proof from a source read first-hand.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Section 4 (p. 5), which states that the classes of automatic and of biautomatic groups have their word problem solvable uniformly, citing the book below.
- D. B. A. Epstein, J. W. Cannon, D. F. Holt, S. V. F. Levy, M. S. Paterson and W. P. Thurston, *Word Processing in Groups*, Jones and Bartlett, 1992, pp. 32 and 112, for solving the word problem uniformly, as cited in the paper above (not read; unverified).
