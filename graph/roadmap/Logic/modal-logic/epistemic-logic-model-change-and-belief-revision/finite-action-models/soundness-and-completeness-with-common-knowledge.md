# Soundness and completeness of action-model logic with common knowledge

Let $L$ be the basic normal multi-modal logic $\mathrm K$ for the finite nonempty set $I$ of agents: the action-friendly base logic without optional axiom schemes, over all Kripke models and with all finite action models permitted. Let $\mathcal K$ be the class of all pointed Kripke models for $I$. Then for every EAL+C formula $F$,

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

This node is still to be broken down. A good expansion states and links the soundness of the action and common-knowledge rule, and of the mix, induction and common-knowledge necessitation steps, over $\mathcal K$, and the completeness argument. The source credits both to Baltag, Moss and Solecki (1999) and to van Ditmarsch, van der Hoek and Kooi (2007), as cited in Baltag and Renne, Appendix G §3; neither is read here.

## Remarks

The setting is restricted on purpose. For an action-friendly $L$, [soundness and completeness without common knowledge](soundness-and-completeness.md) holds for the pointed models of its model class, but a class that is complete for those formulas need not agree on $C$. With one agent, the finite trees pointed at their roots and all pointed Kripke models make the same formulas without common knowledge valid, by reduction and tree models of finite depth. Yet $\neg C\Diamond\top$ is true at the root of every finite tree and false at a single reflexive world.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [Appendix G §3, “EAL_C Soundness and Completeness” and the paragraph before it](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK).
