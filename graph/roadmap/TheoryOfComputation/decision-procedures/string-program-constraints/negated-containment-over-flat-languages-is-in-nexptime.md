# Negated containment over flat variable languages is in NEXPTIME

Satisfiability of one negated containment constraint is decidable in nondeterministic exponential time when every regular membership is given by an explicit flat finite automaton, with the running time measured in that automaton presentation.

**Theorem.** Let

$$
\varphi=\neg\operatorname{Contains}(N,H)\wedge\!\bigwedge_{x\in X}x\in L_x
$$

be a [negated string containment constraint](negated-containment-constraints.md). For every $x$, let an explicitly given NFA $A_x$ accept $L_x$. Call $A_x$ *flat* when any two runs with the same Parikh image are the same run; structurally, such an automaton is a directed acyclic graph connecting non-nested simple loops. If every $A_x$ is flat, then satisfiability of $\varphi$ is in NEXPTIME, measured in the sizes of $N,H$ and the states and transitions of the $A_x$. The terms may contain repeated variables and alphabet letters; the theorem does not add word equations or length constraints.

This bound is for the explicit flat-automaton input. It does not claim the same bound for an arbitrary compact presentation that is merely promised to denote a [flat language](negated-containment-flat-regular-languages.md).

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- Haase's fixed-alternation complexity bound for Presburger arithmetic, cited precisely below: the $\exists\forall\exists$ formula produced by the reduction is in NEXPTIME. No existing graph page states this bound.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2.1, Lemma 4 and its proof sketch.
- Yu-Fang Chen, Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "A uniform framework for handling position constraints in string solving", *Proceedings of the ACM on Programming Languages* 9 (PLDI), 2025, doi:[10.1145/3729273](https://doi.org/10.1145/3729273); read in technical report arXiv:2504.07033v1 ([arXiv](https://arxiv.org/abs/2504.07033v1)): Section 6.4, Theorem 6.5 (the Presburger reduction for one flat negated containment) and Section 7, Theorem 7.4 (the NEXPTIME bound).
- Christoph Haase, "Subclasses of Presburger arithmetic and the weak EXP hierarchy", *Joint Meeting of the Twenty-Third EACSL Annual Conference on Computer Science Logic and the Twenty-Ninth Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, Article 47, 2014, doi:[10.1145/2603088.2603092](https://doi.org/10.1145/2603088.2603092): Theorem 1, the fixed-alternation Presburger bound invoked by Chen et al., Theorem 7.4, for their $\exists\forall\exists$ formula.
