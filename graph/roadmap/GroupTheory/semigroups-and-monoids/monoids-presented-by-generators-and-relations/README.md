# Monoids presented by generators and relations

Let $A$ be a set of generators and let $R$ be any binary relation on the finite words in $A$, including the empty word. The monoid presented by $(A,R)$ is the quotient of the word monoid under concatenation by the smallest multiplicative congruence containing $R$.

## Idea

The relations specify pairs of words, not just pairs of letters. The quotient identifies words according to the congruence these pairs generate.

Source: [Mathlib, `PresentedMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L40 "PresentedMonoid").

## Statements

- [Quotient of the word monoid by defining relations](quotient-of-the-word-monoid-by-defining-relations.md)
- [The generator images generate the presented monoid](the-generator-images-generate-the-presented-monoid.md)
