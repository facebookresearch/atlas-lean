# Composition of monoid homomorphisms

Let $M,N,P$ be sets with a binary multiplication and a distinguished element denoted $1$ in each. Suppose $f:M\to N$ and $g:N\to P$ preserve multiplication and the distinguished element. Their composite is the map of the same kind from $M$ to $P$ given by $x\mapsto g(f(x))$. Neither associativity nor identity laws are assumed for the three multiplications.

## Idea

Composing three such maps only changes the route by which the composite is written; either parenthesization evaluates at $x$ by applying the same three maps in sequence.

Sources:

- [Mathlib, `MonoidHom.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L795 "MonoidHom.comp").
- [Mathlib, `MonoidHom.comp_assoc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Hom/Defs.lean#L836 "MonoidHom.comp_assoc").

## Statements

- [Composing two maps preserving one and multiplication](composing-two-maps-preserving-one-and-multiplica.md)
- [Reassociating a chain of three homomorphisms](reassociating-a-chain-of-three-homomorphisms.md) — This is the associativity law for the composite just defined, so a chain of such maps needs no choice of parentheses.
