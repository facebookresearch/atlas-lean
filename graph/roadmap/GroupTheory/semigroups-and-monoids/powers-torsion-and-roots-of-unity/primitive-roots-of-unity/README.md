# Primitive roots of unity

Let $a$ be an element of a commutative monoid $M$, and let $n$ be a nonnegative integer. The element $a$ is a primitive $n$th root of unity when $a^n=1$ and $n$ divides every nonnegative integer $k$ for which $a^k=1$. This convention includes $n=0$.

## Idea

Primitivity measures the order of $a$: for $n>0$, one reaches $1$ for the first time at the $n$th positive power, not merely at some divisor of $n$.

Sources:

- [Mathlib, `IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L63 "IsPrimitiveRoot").
- [Mathlib, `IsPrimitiveRoot.iff_orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L231 "IsPrimitiveRoot.iff_orderOf").
- [Mathlib, `IsPrimitiveRoot.iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L220 "IsPrimitiveRoot.iff").

## Statements

- [The primitive root condition](the-primitive-root-condition.md)
- [The primitive root of exponent one](the-primitive-root-of-exponent-one.md) — This specializes the primitive-root criterion to $n=1$, for which the identity is the only primitive root.
