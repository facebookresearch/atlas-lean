# Maps from a finitely presented algebra commute with filtered colimits

Fix a commutative ring $R$ with identity and a finitely presented commutative $R$-algebra $S$. For any small filtered diagram $(A_i)$ of commutative $R$-algebras, the canonical comparison of sets

$$\varinjlim_i\operatorname{Hom}_{R\text{-alg}}(S,A_i)\ \longrightarrow\ \operatorname{Hom}_{R\text{-alg}}\!\left(S,\varinjlim_i A_i\right)$$

is a bijection. It sends a map represented at stage $i$ to its composite with the structure map from $A_i$ to the colimit. The colimit on the left is taken in sets; the one on the right is taken in commutative $R$-algebras.

## Related results

- [Equality of algebra maps at a common stage](equality-at-a-common-stage.md)
- [Factoring an algebra map through one stage](factoring-through-a-stage.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (7.12)(2)(a)⇒(b), pp. 44–45, for commutative algebras. Only the implication from finite presentation to bijectivity is stated here.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CommRingCat.preservesFilteredColimits_coyoneda](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FinitePresentation.lean#L161 "CommRingCat.preservesFilteredColimits_coyoneda").
