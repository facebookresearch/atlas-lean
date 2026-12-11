# Theorems of epistemic action logic

Let $L$ be action-friendly and let $\mathcal L_L$ be its action model extension without common knowledge. The set of theorems of its epistemic action logic, written $\mathrm{EAL}(L)\vdash F$, is given by the following axiom schemes and rules in $\mathcal L_L$:

- Every $\mathcal L_L$-instance of the specified axiom schemes of $L$, allowing their formula metavariables to range over $\mathcal L_L$. The inherited rules are exactly modus ponens (from $F$ and $F\to H$, infer $H$) and modal necessitation (from $F$, infer $K_aF$ for any agent $a$). There is no rule of uniform substitution.
- The four action reduction axiom schemes, under their stated restrictions.
- Action necessitation: from a theorem $F$, infer $[A,e]F$ whenever $[A,e]F$ is in $\mathcal L_L$.

Theorems form the least set containing the axiom instances and closed under the rules. These are the action axioms and rules of §3.3; in particular composition is not an additional axiom and replacement is not an additional rule.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Formulas of epistemic action logic](formula.md)
- [Reduction axioms for epistemic action logic](reduction-axioms.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, [§3.3, “The axiomatic theory EAL” and the subsequent “Composition Theorem”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#EAL), and [Appendix D, the axiom schemes and rules of normal multi-modal logic](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-D-normal-ML.html).
