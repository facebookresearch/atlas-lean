# Soundness of epistemic action logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents. Let $L$ be action-friendly for a class $\mathcal C$ of epistemic models, with action model extension $\mathcal L_L$ without common knowledge. A formula is valid if it is true at every world of every model in $\mathcal C$.

For every $F\in\mathcal L_L$, if $\mathrm{EAL}(L)\vdash F$, then $F$ is valid.

Soundness for the schemes and rules of this calculus takes the following form:

- Every instance of the four reduction schemes in $\mathcal L_L$ is valid, with the atomic scheme restricted to propositional letters.
- Every instance of a base axiom scheme of $L$ is valid when its formula metavariables range over $\mathcal L_L$.
- If $F$ and $F\to H$ are valid, then $H$ is valid. If $F$ is valid, then so are $K_aF$ for every agent $a$ and $[A,e]F$ for every pointed action model $(A,e)$ with $[A,e]F\in\mathcal L_L$. The closure assumption on $\mathcal C$ applies only to permitted actions executable in the model being updated.

## Depends on

- [Epistemic models](../epistemic-logic/model.md)
- [Action models](action-model.md)
- [Formulas of epistemic action logic](formula.md)
- [Action-friendly modal logics](action-friendly-logic.md)
- [Satisfaction in epistemic action logic](satisfaction.md)
- [Reduction axioms for epistemic action logic](reduction-axioms.md)
- [Theorems of epistemic action logic](derivable.md)

## Proof depends on

- [Product update by an action model](product-update.md)

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, §3.3, “Action-friendly logic”, “The axiomatic theory EAL” and the soundness direction of “EAL Soundness and Completeness”; Appendix D, “Normal modal logic”, for the inherited schemes and rules.
