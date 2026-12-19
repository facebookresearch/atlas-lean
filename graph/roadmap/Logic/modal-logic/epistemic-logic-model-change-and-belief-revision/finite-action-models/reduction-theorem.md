# Reduction theorem for epistemic action logic

Let $L$ be action-friendly. For every formula $F$ of its action model extension $\mathcal L_L$ without common knowledge, there is an action-free formula $F^{\circ}$ in the static multi-agent modal language of $L$ such that $\mathrm{EAL}(L)\vdash F\leftrightarrow F^{\circ}$.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Formulas of epistemic action logic](formula.md)
- [Theorems of epistemic action logic](derivable.md)

## Proof depends on

- [Reduction axioms for epistemic action logic](reduction-axioms.md)

## Expansion

State the proof prerequisites for eliminating all action modalities in this presentation: admissible replacement in an action's scope, and a well-founded reduction that covers the falsity and implication primitives as well as atoms, knowledge, and nested actions (including the preconditions of every event). The local axioms alone are not an induction argument; the proof must justify the recursive calls and how it transports the equivalences through the constructors without adding a rule to the calculus.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [§3.3, “EAL Reduction Theorem”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi); [Appendix H](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-H-recursion.html) discusses reduction orderings for the source's syntax with primitive negation and conjunction.
