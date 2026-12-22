# Pointwise monoid of homomorphisms

Let $M$ have a binary multiplication with a two-sided identity and let $N$ be a commutative monoid. The multiplication- and identity-preserving maps from $M$ to $N$ form a commutative monoid: the identity is the constant map with value $1_N$, and the product of $f$ and $g$ takes $x$ to $f(x)g(x)$. Powers are evaluated pointwise. Associativity in $M$ is not needed.

## Idea

Commutativity matters in the target: expanding a product at $xy$ puts $f(y)$ next to $g(x)$ in the opposite order from multiplying the two values at $x$ and $y$.

Sources:

- [Mathlib, `MonoidHom.instCommMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Instances.lean#L79 "MonoidHom.instCommMonoid").
- [Mathlib, `MonoidHom.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Basic.lean#L270 "MonoidHom.mul").

## Statements

- [The commutative monoid of pointwise products of maps](the-commutative-monoid-of-pointwise-products-of.md)
- [Precomposition distributes over pointwise multiplication](precomposition-distributes-over-pointwise-multip.md) — This shows how the pointwise multiplication interacts with restriction along a homomorphism.
