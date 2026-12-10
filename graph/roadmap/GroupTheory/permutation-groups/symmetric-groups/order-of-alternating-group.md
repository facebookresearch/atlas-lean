# The alternating group of a finite set with at least two elements has index two in the symmetric group

Let $X$ be a finite set with at least two elements. Then the [alternating group](alternating-group.md) $A(X)$ has [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) $2$ in $\operatorname{Sym}(X)$. Equivalently $2\,|A(X)| = |\operatorname{Sym}(X)|$, so for $|X| = n \ge 2$ one has $|A_n| = n!/2$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 65.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`alternatingGroup.index_eq_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L112 "alternatingGroup.index_eq_two"), in `Mathlib.GroupTheory.SpecificGroups.Alternating`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the equivalent identity $2\,|A(X)| = |\operatorname{Sym}(X)|$: [`two_mul_card_alternatingGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L132 "two_mul_card_alternatingGroup"), in `Mathlib.GroupTheory.SpecificGroups.Alternating`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for $|A_n| = n!/2$: [`card_alternatingGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L136 "card_alternatingGroup"), in `Mathlib.GroupTheory.SpecificGroups.Alternating`.
