# Satisfaction of action-model formulas with common knowledge

On pointed epistemic models, use the clauses for satisfaction in epistemic action logic for letters, falsity, implication, individual knowledge and action modalities. For the additional constructor, $M,w\models C_GF$ holds exactly when $M,v\models F$ for every $v$ reachable from $w$ by a finite path of edges in $\bigcup_{a\in G} R_a$, including the zero-step path to $w$.

In evaluating $[A,e]F$, all preconditions, including ones with common knowledge, are interpreted in the original model; if $e$ is executable, the scope $F$ is evaluated in the product model at $(w,e)$. Thus for $[A,e]C_GF$ at an executable point, the paths are in the product model, using its agent relations on the surviving world-event pairs. The nonexecutable case is vacuously true, as with other action formulas.

## Depends on

- [Action-model formulas with common knowledge](common-knowledge-formula.md)
- [Product update by an action model](product-update.md)
- [Satisfaction in epistemic action logic](satisfaction.md)
- [Satisfaction in an epistemic model](../epistemic-logic/sat.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [Appendix G §3, (EAL+C) and its semantics](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK), [§3.3, action-modality truth clause](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) and [Appendix A, satisfaction clause for common knowledge](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-A-kripke.html#ML-Semantics).
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.1, Definition 33 and discussion of $[U,e]C_B\varphi$, pp. 1643–1644; §4.2, Definition 35 and the common-knowledge reading of $[B^*]$, pp. 1644–1646. The precondition-only product is the case of identity substitutions.
