# Satisfaction in epistemic action logic

For a pointed epistemic model $(M,w)$ and a formula of epistemic action logic without common knowledge, write $M,w\models F$ when $F$ is true at $w$. A letter $p$ is true when the valuation at $w$ makes it true; $\bot$ is never true; $F\to H$ is true when truth of $F$ implies truth of $H$; $K_a F$ is true when $F$ is true at each $R_a$-successor of $w$. The additional clause is:

- If $M,w\not\models\operatorname{pre}^A(e)$, then $M,w\models[A,e]F$.
- If $M,w\models\operatorname{pre}^A(e)$, then $M,w\models[A,e]F$ exactly when $M[A],(w,e)\models F$.

All event preconditions used to form $M[A]$ are evaluated in the original model $M$. For the recursive definition, use the stages of the language: at stage $n+1$ the preconditions of a constructor's action model have semantics from stage $n$, and the remaining recursion at stage $n+1$ is on the formula constructors, including the scope $F$ of $[A,e]F$.

## Depends on

- [Formulas of epistemic action logic](formula.md)
- [Product update by an action model](product-update.md)
- [Satisfaction in an epistemic model](../epistemic-logic/sat.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [§3.3, satisfaction clause for action modalities](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi), [Appendix A, satisfaction clauses](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-A-kripke.html#ML-Semantics) and [Appendix H, final paragraphs on induction on the language stages](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-H-recursion.html).
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.1, the modal truth clause after Definition 33, p. 1643, in the identity-substitution case.
