# Monoids presented by generators and relations

Let $A$ be a set of generators and let $R$ be any binary relation on the finite words in $A$, including the empty word. The monoid presented by $(A,R)$ is the quotient of the word monoid under concatenation by the smallest multiplicative congruence containing $R$.

## Idea

To define a homomorphism from the presented monoid, choose images of the generators in a target monoid so that the two words in each defining relation evaluate equally; these choices determine the homomorphism uniquely.

Sources:

- [Mathlib, `PresentedMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L40 "PresentedMonoid").
- [Mathlib, `PresentedMonoid.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L127 "PresentedMonoid.lift").
- [Mathlib, `PresentedMonoid.lift_of`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L136 "PresentedMonoid.lift_of").
- [Mathlib, `PresentedMonoid.toMonoid.unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L131 "PresentedMonoid.toMonoid.unique").

## Statements

- [Quotient of the word monoid by defining relations](quotient-of-the-word-monoid-by-defining-relations.md)
- [The generator images generate the presented monoid](the-generator-images-generate-the-presented-monoid.md)
- [Word map to a presented monoid](word-map-to-a-presented-monoid.md)
- [Defining relations hold in the presented monoid](defining-relations-hold-in-the-presented-monoid.md)
