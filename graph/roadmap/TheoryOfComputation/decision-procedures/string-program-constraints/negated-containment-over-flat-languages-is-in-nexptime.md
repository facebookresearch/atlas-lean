# Negated containment over flat variable languages is in NEXPTIME

Satisfiability of one negated containment constraint is decidable in nondeterministic exponential time when every variable is restricted to a flat regular language.

**Theorem.** Let

$$
\varphi=\neg\operatorname{Contains}(N,H)\wedge\!\bigwedge_{x\in X}x\in L_x
$$

be a [negated string containment constraint](negated-containment-constraints.md). If every $L_x$ is [flat](negated-containment-flat-regular-languages.md), then satisfiability of $\varphi$ is in NEXPTIME. The terms may contain repeated variables and alphabet letters; the theorem does not add word equations or length constraints.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Cooper's theorem](../presburger-arithmetic-and-real-addition/cooper-s-theorem.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2.1, Lemma 4 and its proof sketch.
- Yu-Fang Chen, Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "A uniform framework for handling position constraints in string solving", *Proceedings of the ACM on Programming Languages* 9 (PLDI), 2025, doi:[10.1145/3729273](https://doi.org/10.1145/3729273); read in technical report arXiv:2504.07033v1 ([arXiv](https://arxiv.org/abs/2504.07033v1)): Section 6.4, Theorem 6.5 (the Presburger reduction for one flat negated containment) and Section 7, Theorem 7.4 (the NEXPTIME bound).
