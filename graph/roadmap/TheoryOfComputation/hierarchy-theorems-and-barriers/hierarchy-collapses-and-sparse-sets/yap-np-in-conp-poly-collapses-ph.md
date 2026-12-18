# Yap's theorem: NP ⊆ coNP/poly collapses the polynomial hierarchy

Yap's theorem is the co-nondeterministic analogue of Karp–Lipton: if every NP language has co-nondeterministic polynomial-size advice, then the polynomial hierarchy collapses to its third level.

**Theorem (Yap, 1983).** If $\mathrm{NP} \subseteq \mathrm{coNP}/\mathrm{poly}$, then $\mathrm{PH} = \Sigma_3^p = \Pi_3^p$.

## Expansion

Fix a coNP machine with advice deciding $\mathrm{SAT}$. A $\Sigma_3^p$ machine guesses the advice string, universally verifies that it is correct on all formulas of the relevant length using self-reducibility of $\mathrm{SAT}$ (each correct advice is checked by a $\Pi_2^p$ predicate), and then simulates $\Pi_3^p$ quantifier blocks by replacing the innermost $\mathrm{NP}$ queries with the advised $\mathrm{coNP}$ computation, collapsing $\Pi_3^p$ into $\Sigma_3^p$.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonuniform classes $\mathcal{C}/\mathrm{poly}$ for $\mathcal{C} = \mathrm{coNP}$.
- Downward self-reducibility of $\mathrm{SAT}$ used to verify advice.

## Depends on

- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Sources

- C.-K. Yap, "Some consequences of non-uniform conditions on uniform classes", Theoretical Computer Science 26(3) (1983), 287–300, [doi:10.1016/0304-3975(83)90020-8](https://doi.org/10.1016/0304-3975%2883%2990020-8) (main theorem, stated in the abstract and Section 1).
