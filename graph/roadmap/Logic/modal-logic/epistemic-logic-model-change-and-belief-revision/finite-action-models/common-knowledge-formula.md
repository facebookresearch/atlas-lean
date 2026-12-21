# Action-model formulas with common knowledge

Keep the nonempty set of propositional letters and the finite nonempty set $I$ of agents of epistemic action logic. Its extension with common knowledge, EAL+C, uses the same staged grammar, with one change: at every stage, including the action-free stage, also allow $C_G F$ for any $G\subseteq I$ whenever $F$ is a formula of that stage. At stage $n+1$ an action modality $[A,e]F$ still requires every precondition of $A$ to belong to stage $n$, now in the language with common knowledge. In particular, common knowledge can occur both inside preconditions and inside the scope of the action modality. The full language is the union of the stages.

## Depends on

- [Action models](action-model.md)
- [Formulas of epistemic action logic](formula.md)
- [Epistemic formulas](../epistemic-logic/formula.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [Appendix G §3, grammar (EAL+C)](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK) and [Appendix H, language stages](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-H-recursion.html). The source denotes the common-knowledge constructor $C_G F$ by $[G^*]F$.
