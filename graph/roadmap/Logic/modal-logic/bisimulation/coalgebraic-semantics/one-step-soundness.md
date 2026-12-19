# One-step soundness

Fix a set endofunctor $T$, a modal signature $\Lambda$ with a predicate lifting $[\![L]\!]$ of the matching arity for each $L\in\Lambda$, a countable set $P$ of propositional variables, and a set $\mathcal A$ of rank-one axioms. For each set $X$, put $U_X=TX$ and use the one-step semantics in which the atom $L(A_1,\ldots,A_n)$ denotes $[\![L]\!]_X(A_1,\ldots,A_n)$. For $\psi\in\mathcal A$ and $\tau\colon P\to\mathcal P(X)$, form a one-step instance $\psi^\tau$ by evaluating each modal argument with variables interpreted by $\tau$, falsity by the empty set, negation by complement in $X$, and conjunction by intersection. Keep the Boolean connectives outside the modal arguments as syntax. The axioms $\mathcal A$ are one-step sound if the following holds for every set $X$: whenever a one-step formula $\varphi$ is true under every Boolean truth assignment to the one-step atoms that makes all instances $\psi^\tau$ true, its one-step denotation is $[\![\varphi]\!]_X^1=U_X$.

## Depends on

- [Rank-one modal axiom](rank-one-modal-axiom.md)
- [One-step semantics](one-step-semantics.md)
- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

None.

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, doi:10.4230/LIPIcs.STACS.2009.1855, Section 1, Definition 1.8, p. 677.
