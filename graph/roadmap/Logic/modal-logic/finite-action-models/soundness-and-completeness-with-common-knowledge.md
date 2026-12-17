# Soundness and completeness of action-model logic with common knowledge

Let $L$ be an action-friendly base logic, and let $\mathcal K$ be a class of pointed epistemic models for which the epistemic action logic of $L$ is sound and complete: for every formula $F$ of epistemic action logic without common knowledge, $\mathrm{EAL}(L)\vdash F$ exactly when $F$ is true at every pointed model of $\mathcal K$. Then for every EAL+C formula $F$,

$$
\mathrm{EAL}_C(L)\vdash F\quad\Longleftrightarrow\quad\mathcal K\models F,
$$

where $\mathcal K\models F$ means that $F$ is true at every pointed model of $\mathcal K$ under [the satisfaction relation with common knowledge](common-knowledge-satisfaction.md). This is completeness for validity, not for derivability from arbitrary premises.

## Depends on

- [The action-model calculus with common knowledge](eal-c-calculus.md)
- [Satisfaction of action-model formulas with common knowledge](common-knowledge-satisfaction.md)
- [Theorems of epistemic action logic](derivable.md)
- [Action-friendly modal logics](action-friendly-logic.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. A good expansion states and links the soundness of the action and common-knowledge rule, and of the mix, induction and common-knowledge necessitation steps, over $\mathcal K$, and the completeness argument, which cannot pass through a reduction theorem, as there is none for this calculus. The source credits both to Baltag, Moss and Solecki (1999) and to van Ditmarsch, van der Hoek and Kooi (2007), as cited in Baltag and Renne, Appendix G §3; neither is read here.

## Remarks

For an action-friendly $L$, the class $\mathcal C_*$ of pointed models of its model class is such a class $\mathcal K$, by [Soundness and completeness for action-friendly logics](soundness-and-completeness.md).

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [Appendix G §3, “EAL_C Soundness and Completeness” and the paragraph before it](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK).
