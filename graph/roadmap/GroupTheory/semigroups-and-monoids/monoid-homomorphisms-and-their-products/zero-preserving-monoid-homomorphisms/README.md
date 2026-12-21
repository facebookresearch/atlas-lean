# Zero-preserving monoid homomorphisms

Let $M$ and $N$ each carry a multiplication, a two-sided identity $1$, and a two-sided absorbing element $0$. A zero-preserving monoid homomorphism consists of a function $f:M\to N$ satisfying $f(0)=0$, $f(1)=1$ and $f(xy)=f(x)f(y)$ for all $x,y\in M$. These conditions do not require the multiplication to be associative or $0$ and $1$ to be distinct.

## Idea

A multiplicative isomorphism between structures with zero and one automatically gives one of these homomorphisms: an isomorphism cannot change which element absorbs every product or which one acts as the identity.

Sources:

- [Mathlib, `MonoidWithZeroHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Hom.lean#L73 "MonoidWithZeroHom").
- [Mathlib, `MulEquiv.toMonoidWithZeroHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Equiv.lean#L43 "MulEquiv.toMonoidWithZeroHom").

## Statements

- [Maps preserving multiplication, zero and one](maps-preserving-multiplication-zero-and-one.md)
- [A multiplicative equivalence as a map preserving zero and one](a-multiplicative-equivalence-as-a-map-preserving.md) — This constructs an example from a multiplicative equivalence, without taking preservation of zero and one as additional hypotheses.
