# The monoid presented by two unital magmas

Let $A$ and $B$ be sets with binary multiplications and two-sided identities. The associative monoid presented by $A$ and $B$ is the quotient of the free monoid of finite words in the disjoint union $A\sqcup B$ by the least multiplicative congruence in which two consecutive letters from the same factor equal their product in that factor, and the identity letter of either factor equals the empty word. Multiplication is concatenation of representatives, with the empty word as identity. Associativity in $A$ and $B$ is not assumed.

## Idea

Think of evaluating a word in a target monoid. Read each letter using the map for the factor it came from, then multiply the answers in word order. This evaluation respects the relations defining the presented monoid.

Source: Mathlib, [Monoid.Coprod.liftEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coprod/Basic.lean#L457 "Monoid.Coprod.liftEquiv").

## Statements

- [Multiplying words from two unital factors](two-factor-words.md) — `Monoid.Coprod`.
- [Monoid homomorphisms out of the presented monoid](pair-of-homomorphisms.md) — gives the mapping property of the construction for monoid targets.
- [The left factor embeds in the free product of two monoids](left-factor-embeds-in-the-free-product.md) (`Monoid.Coprod.inl_injective`)
- [The right factor embeds in the free product of two monoids](right-factor-embeds-in-the-free-product.md) (`Monoid.Coprod.inr_injective`)
