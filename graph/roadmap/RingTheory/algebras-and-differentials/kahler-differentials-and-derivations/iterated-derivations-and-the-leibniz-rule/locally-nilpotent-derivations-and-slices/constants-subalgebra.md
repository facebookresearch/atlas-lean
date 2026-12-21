# The constants of a derivation form a subalgebra

Let $R$ be a commutative semiring with identity, $A$ a commutative unital $R$-algebra and $M$ an additive commutative monoid with semimodule structures over $R$ and $A$. For any $R$-derivation $D:A\to M$, the kernel

$$\ker D=\{a\in A:D(a)=0\}$$

is an $R$-subalgebra of $A$, called the **subalgebra of constants** of $D$. This includes the zero derivation and does not require additive cancellation in $M$.

## Depends on

- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)
- [Subalgebras over a commutative semiring](subalgebras.md)

## Proof depends on

- [Derivations vanish on scalars](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/derivations-vanish-on-scalars.md)

## Expansion

The target is a subalgebra with membership condition $a\in\ker D$ if and only if $D(a)=0$, for a general semimodule target $M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the definitions of [Derivation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L47 "Derivation") and [Subalgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L29 "Subalgebra") only. The result is derived here.
