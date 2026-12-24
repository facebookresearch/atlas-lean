# Soundness and completeness for action-friendly logics

Let $L$ be action-friendly with model class $\mathcal C$ and action model extension $\mathcal L_L$ without common knowledge. Let $\mathcal C_*$ contain all pointed models $(M,w)$ with $M\in\mathcal C$ and $w$ a world of $M$. For every $F\in\mathcal L_L$,

$$
\mathrm{EAL}(L)\vdash F\quad\Longleftrightarrow\quad\mathcal C_*\models F,
$$

where $\mathcal C_*\models F$ means that $F$ is true at every pointed model of $\mathcal C_*$. This is completeness for validity, not a claim about derivability from arbitrary premises.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md)
- [Satisfaction in epistemic action logic](satisfaction.md)
- [Theorems of epistemic action logic](derivable.md)

## Proof depends on

- [Soundness of epistemic action logic](soundness.md)
- [Reduction theorem for epistemic action logic](reduction-theorem.md)

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Fall 2026 edition, §3.3, “EAL Soundness and Completeness” and the preceding paragraph](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi).
