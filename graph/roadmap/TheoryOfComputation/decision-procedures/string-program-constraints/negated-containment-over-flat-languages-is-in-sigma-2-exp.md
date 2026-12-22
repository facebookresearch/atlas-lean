# Negated containment over flat variable languages is in $\mathsf{\Sigma}^{\mathsf{EXP}}_2$

Satisfiability of one negated containment constraint belongs to the second level $\mathsf{\Sigma}^{\mathsf{EXP}}_2$ of the weak exponential hierarchy, and hence to EXPSPACE, when every regular membership is given by an explicit flat finite automaton and the input size is measured in that presentation.

**Theorem.** Let

$$
\varphi=\neg\operatorname{Contains}(N,H)\wedge\!\bigwedge_{x\in X}x\in L_x
$$

be a [negated string containment constraint](negated-containment-constraints.md). For every $x$, let an explicitly given NFA $A_x$ accept $L_x$. The Parikh image of a run $R$ is the function $\operatorname{PI}_R$ that maps each transition $t$ of $A_x$ to the number of occurrences of $t$ in $R$. Call $A_x$ *flat* when $\operatorname{PI}_{R_1}=\operatorname{PI}_{R_2}$ implies $R_1=R_2$ for every two runs $R_1,R_2$; structurally, such an automaton is a directed acyclic graph connecting non-nested simple loops. If every $A_x$ is flat, then satisfiability of $\varphi$ is in $\mathsf{\Sigma}^{\mathsf{EXP}}_2$, measured in the sizes of $N,H$ and the states and transitions of the $A_x$. The terms may contain repeated variables and alphabet letters; the theorem does not add word equations or length constraints.

This bound is for the explicit flat-automaton input. It does not claim the same bound for an arbitrary compact presentation that is merely promised to denote a [flat language](negated-containment-flat-regular-languages.md).

The PLDI source states a NEXPTIME bound, but its reduction produces a three-block $\exists\forall\exists$ Presburger formula. Haase's Theorem 1 places the $\Sigma_3$ fragment of Presburger arithmetic in $\mathsf{\Sigma}^{\mathsf{EXP}}_2$, not in NEXPTIME. No checked source supplies a tighter argument for the formulas produced here, so only the supported $\mathsf{\Sigma}^{\mathsf{EXP}}_2$ upper bound is recorded. This class is contained in EXPSPACE.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- Haase's fixed-alternation complexity bound for Presburger arithmetic, cited precisely below: the three-block $\Sigma_3$ fragment belongs to $\mathsf{\Sigma}^{\mathsf{EXP}}_2$. No existing graph page states this bound.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 2.1, Lemma 4 and its proof sketch, which state NEXPTIME but delegate the complexity argument to the PLDI source below.
- Yu-Fang Chen, Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "A uniform framework for handling position constraints in string solving", *Proceedings of the ACM on Programming Languages* 9 (PLDI), 2025, doi:[10.1145/3729273](https://doi.org/10.1145/3729273); read in technical report arXiv:2504.07033v1 ([arXiv](https://arxiv.org/abs/2504.07033v1)): Section 2 (transition-count Parikh images and flat automata), Section 6.4, Theorem 6.5 (the Presburger reduction), and Section 7, Theorem 7.4 and its proof (the three-block $\exists\forall\exists$ formula).
- Christoph Haase, "Subclasses of Presburger arithmetic and the weak EXP hierarchy", *Joint Meeting of the Twenty-Third EACSL Annual Conference on Computer Science Logic and the Twenty-Ninth Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, Article 47, 2014, doi:[10.1145/2603088.2603092](https://doi.org/10.1145/2603088.2603092): Theorem 1, under which the $\Sigma_3$ fragment of Presburger arithmetic is $\mathsf{\Sigma}^{\mathsf{EXP}}_2$-complete; the weak exponential hierarchy lies between NEXPTIME and EXPSPACE.
