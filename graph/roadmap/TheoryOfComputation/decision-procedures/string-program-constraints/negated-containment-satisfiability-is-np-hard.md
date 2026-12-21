# Negated containment satisfiability is NP-hard

Satisfiability of a single negated containment predicate with regular memberships is NP-hard even when every variable ranges over the two one-letter words $0$ and $1$.

**Theorem.** The satisfiability problem for [negated string containment constraints](negated-containment-constraints.md) is [NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)-hard. This already holds over the alphabet $\{0,1,\triangle\}$ for instances in which:

- the needle is the fixed word $0000011$;
- every variable has membership language $\{0,1\}$;
- the haystack is one term made from those variables and fixed words over $\{0,1,\triangle\}$.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [3SAT is NP-hard](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2, Theorem 2.
- Yu-Fang Chen, Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "A uniform framework for handling position constraints in string solving", *Proceedings of the ACM on Programming Languages* 9 (PLDI), 2025, doi:[10.1145/3729273](https://doi.org/10.1145/3729273); read in technical report arXiv:2504.07033v1 ([arXiv](https://arxiv.org/abs/2504.07033v1)): Section 7, Theorem 7.5; Appendix D, reduction (47)–(48) and Theorem D.1.
