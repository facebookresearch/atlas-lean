# Strong one-step completeness over finite sets

Fix a set endofunctor $T$, a modal signature $\Lambda$ with a predicate lifting $[\![L]\!]$ of the matching arity for each $L\in\Lambda$, a countable set $P$ of propositional variables, and a set $\mathcal A$ of rank-one axioms. For each set $X$, put $U_X=TX$ and use the one-step semantics in which the atom $L(A_1,\ldots,A_n)$ denotes $[\![L]\!]_X(A_1,\ldots,A_n)$. Instantiate an axiom over $X$ by choosing a valuation $\tau\colon P\to\mathcal P(X)$ and evaluating each modal argument with variables interpreted by $\tau$, falsity by the empty set, negation by complement in $X$, and conjunction by intersection. Keep the Boolean connectives outside the modal arguments as syntax. The axioms are strongly one-step complete over finite sets if the following holds for every finite set $X$, including the empty set. Let $\Phi$ be any set of one-step formulas over $X$, possibly infinite. Suppose that for every finite subset $F\subseteq\Phi$, including $F=\varnothing$, there is a Boolean truth assignment to the one-step atoms that makes all axiom instances over $X$ and all formulas in $F$ true. Then there is a single $t\in U_X$ such that $t\in[\![\varphi]\!]_X^1$ for every $\varphi\in\Phi$.

## Depends on

- [Rank-one modal axiom](rank-one-modal-axiom.md)
- [One-step semantics](one-step-semantics.md)
- [Predicate liftings and coalgebraic modal logic](predicate-liftings-and-coalgebraic-modal-logic.md)

## Proof depends on

None.

## Sources

- L. Schröder and D. Pattinson, "Strong completeness of coalgebraic modal logics", STACS 2009, LIPIcs 3, 673–684, doi:10.4230/LIPIcs.STACS.2009.1855, Section 1, Definition 1.8, p. 677, and Section 2, Definition 2.4, p. 679.
