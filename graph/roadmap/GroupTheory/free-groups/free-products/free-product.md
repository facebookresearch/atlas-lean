# Free product of monoids and groups

For a family of monoids $(M_i)_{i\in I}$, their **free product** $\ast_{i\in I}M_i$ is the quotient of the free monoid on the disjoint union of the $M_i$ by the relations identifying each factor's identity with the empty word and replacing two consecutive letters from one factor by their product in that factor.

The canonical maps from the factors have the coproduct universal property: a family of monoid homomorphisms $M_i\to N$ extends uniquely to a homomorphism $\ast_iM_i\to N$. When the factors are groups, this construction is a group and is their free product as groups. The notation $A\ast B$ denotes the two-factor case. Mathlib represents this binary coproduct separately as [`Monoid.Coprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coprod/Basic.lean#L144 "Monoid.Coprod"), with scoped notation `A ∗ B`; it has the coproduct universal property for those same two factors.

## Sources

- Mathlib, [`Monoid.CoprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L97 "Monoid.CoprodI"), with its canonical maps and universal property.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Université Paris-Saclay, 2025–2026: [§3.1.1, Example, p. 98](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=98) (universal property for two groups).
