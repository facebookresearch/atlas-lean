# Reduction axioms for epistemic action logic

Write $\operatorname{pre}(e)$ for the precondition of event $e$ in $A$, and $Q_a$ for the relation of agent $a$ in $A$. The four reduction axiom schemes for an action-friendly logic are the following, with all displayed formulas required to belong to its action model extension $\mathcal L_L$:

1. $[A,e]p\leftrightarrow(\operatorname{pre}(e)\to p)$, only for propositional letters $p$;
2. $[A,e](F\land H)\leftrightarrow([A,e]F\land[A,e]H)$;
3. $[A,e]\neg F\leftrightarrow(\operatorname{pre}(e)\to\neg[A,e]F)$;
4. $[A,e]K_aF\leftrightarrow\bigl(\operatorname{pre}(e)\to\bigwedge_{eQ_af} K_a[A,f]F\bigr)$.

In the fourth scheme the conjunction is over the finitely many $a$-successors of $e$ in $A$; the empty conjunction is $\top$. Negation and conjunction use their epistemic formula abbreviations; $\top$ abbreviates $\bot\to\bot$ and the biconditional abbreviates the conjunction of the two implications.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Formulas of epistemic action logic](formula.md)
- [Negation of epistemic formulas](../epistemic-logic/not.md)
- [Conjunction encoded with implication and falsity](../epistemic-logic/and.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Fall 2026 edition, §3.3, “The axiomatic theory EAL”, reduction axioms 1–4](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#EAL); [§2.1, language (ML) and Boolean abbreviations](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#PublAnnoLogi). The source has $[a]$ for $K_a$ and primitive negation and conjunction.
