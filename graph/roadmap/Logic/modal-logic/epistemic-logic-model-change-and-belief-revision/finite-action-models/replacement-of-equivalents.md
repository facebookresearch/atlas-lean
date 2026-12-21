# Replacement of provable equivalents in epistemic action logic

Let $L$ be action-friendly and write $\vdash$ for theoremhood in $\mathrm{EAL}(L)$ without common knowledge. Write $F\leftrightarrow G$ for $(F\to G)\land(G\to F)$.

In a formula $H\in\mathcal L_L$, choose $n\ge 1$ pairwise disjoint occurrences of subformulas $F_1,\ldots,F_n$. They may lie in either argument of an implication, under individual knowledge or in the scope $U$ of $[A,e]U$ for a permitted pointed action $(A,e)$, but not inside any event precondition.

For each $i$ let $G_i\in\mathcal L_L$ satisfy $\vdash F_i\leftrightarrow G_i$. If $H'$ is obtained by simultaneously replacing the selected occurrences by the corresponding $G_i$, then $\vdash H\leftrightarrow H'$.

## Depends on

- [Action-friendly modal logics](action-friendly-logic.md) — the base calculus and the permitted action models.
- [Action models](action-model.md) — pointed actions and event preconditions.
- [Formulas of epistemic action logic](formula.md) — the staged syntax and Boolean abbreviations.
- [Theorems of epistemic action logic](derivable.md) — the derivability relation $\vdash$.

## Proof depends on

- [Reduction axioms for epistemic action logic](reduction-axioms.md) — the schemes for conjunction and negation.

## Expansion

The missing results are monotonicity of each permitted action modality for provable implication and congruence of implication and individual knowledge for provable equivalence.

## Sources

The replacement theorem is derived here.

- For the language and calculus only: A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [§3.3, language (EAL) and the axiomatic theory EAL](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) (not read; unverified).
