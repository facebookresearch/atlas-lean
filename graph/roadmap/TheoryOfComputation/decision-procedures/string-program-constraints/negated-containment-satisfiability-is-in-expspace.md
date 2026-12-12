# Negated containment satisfiability is in EXPSPACE

Satisfiability of one negated string containment constraint with regular membership constraints is decidable in exponential space when each membership language is presented by a deterministic finite automaton.

**Theorem.** Fix a finite nonempty alphabet $\Sigma$. The following problem belongs to [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md): given terms $N,H\in(X\cup\Sigma)^*$ and, for each variable $x\in X$, a deterministic finite automaton for a regular language $L_x$, decide whether there is an assignment $\sigma:X\to\Sigma^*$ such that

$$
\sigma(x)\in L_x\quad\text{for every }x\in X,
\qquad
\sigma(H)\neq u\sigma(N)v\quad\text{for all }u,v\in\Sigma^*.
$$

The size measure consists of the two terms and the deterministic automata. The theorem covers exactly one negated containment predicate together with regular memberships. It makes no complexity claim in the size of nondeterministic automata, and it does not cover several negated containments or their combination with length constraints or disequalities.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [The negated-containment decision procedure is sound and complete](negated-containment-algorithm-is-correct.md)
- [Negated containment over flat variable languages is in NEXPTIME](negated-containment-over-flat-languages-is-in-nexptime.md)
- [NEXP is contained in EXPSPACE](../../complexity-classes/containments-between-time-and-space-classes/nexp-subset-expspace.md)

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 5.1 (the deterministic-automaton size measures $M_Q$, $M_{\mathrm{Lit}}$ and $M_\alpha$), Section 6 (the computable bounds $\lambda_Q$, $\lambda_{\mathrm{Flat}}$ and $\lambda_\kappa$), and Section 7, Theorem 28 and its proof sketch; Section 8 for the stated scope beyond this theorem.
