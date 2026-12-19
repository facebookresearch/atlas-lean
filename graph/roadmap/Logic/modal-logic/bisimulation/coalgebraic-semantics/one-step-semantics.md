# One-step semantics

Fix a set endofunctor $T$ and a modal signature $\Lambda$ with a predicate lifting $[\![L]\!]$ of the matching arity for each $L\in\Lambda$. Let $X$ be a set, write $\mathcal P(X)$ for its set of subsets, and put $U_X=TX$. The one-step formulas over $X$ are the elements of $\operatorname{Prop}(\Lambda(\mathcal P(X)))$. The one-step denotation $[\![\varphi]\!]_X^1\subseteq U_X$ is defined recursively: an atom $L(A_1,\ldots,A_n)$ denotes $[\![L]\!]_X(A_1,\ldots,A_n)$, falsity denotes $\varnothing$, negation takes complements in $U_X$, and conjunction takes intersections.

## Depends on

- [Rank-one modal axiom](rank-one-modal-axiom.md)
- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

None.

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, doi:10.4230/LIPIcs.STACS.2009.1855, Section 1, Definition 1.8, p. 677.
