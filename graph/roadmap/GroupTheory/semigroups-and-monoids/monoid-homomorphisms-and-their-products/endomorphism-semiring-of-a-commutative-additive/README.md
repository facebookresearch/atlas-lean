# Endomorphism semiring of a commutative additive monoid

For a commutative additive monoid $M$, the maps $M\to M$ preserving zero and addition form a semiring. The sum of $f$ and $g$ is $x\mapsto f(x)+g(x)$; their product is $x\mapsto f(g(x))$. The zero is the constant zero map, the one is the identity map, and a natural number $n$ acts as the map taking $x$ to the sum of $n$ copies of $x$.

## Idea

The natural number $2$ in this semiring is the doubling map, not a constant map: adding the identity endomorphism to itself sends each input $x$ to $x+x$.

Sources:

- [Mathlib, `AddMonoid.End.instSemiring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/End.lean#L43 "AddMonoid.End.instSemiring").
- [Mathlib, `AddMonoid.End.natCast_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/End.lean#L38 "AddMonoid.End.natCast_apply").

## Statements

- [Addition and composition on additive endomorphisms](addition-and-composition-on-additive-endomorphis.md)
- [Endomorphisms of an abelian group form a ring](endomorphisms-of-an-abelian-group-form-a-ring.md) — With additive inverses in the underlying monoid the same operations specialize to a ring, with pointwise negatives.
