# Primitive roots of unity

Let $a$ be an element of a commutative monoid $M$, and let $n$ be a nonnegative integer. The element $a$ is a primitive $n$th root of unity when $a^n=1$ and $n$ divides every nonnegative integer $k$ for which $a^k=1$. This convention includes $n=0$.

## Idea

The divisibility condition describes all exponents returning to one, rather than checking only a particular power.

Source: [Mathlib, `IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63 "IsPrimitiveRoot").

## Statements

- [The primitive root condition](the-primitive-root-condition.md)
- [The primitive root of exponent one](the-primitive-root-of-exponent-one.md)
