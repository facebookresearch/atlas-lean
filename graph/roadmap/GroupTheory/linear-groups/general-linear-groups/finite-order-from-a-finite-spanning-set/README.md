# Finite order from a finite spanning set

Let $R$ be a semiring and $M$ a left $R$-module whose addition is a commutative monoid. Suppose a finite subset $S$ spans $M$ over $R$. If an invertible $R$-linear map $u:M\to M$ satisfies $u(S)\subseteq S$, then $u^k$ is the identity for some positive integer $k$. The spanning set need not be a basis or be nonempty.

## Idea

On the finite set $S$, the injective map $u$ is a permutation. Take a power that fixes each point of $S$. Linearity then makes that same power fix every linear combination of those points, hence all of $M$.

Source: Mathlib, [the permutation argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteSpan.lean#L22 "LinearEquiv.isOfFinOrder_of_finite_of_span_eq_top_of_mapsTo").

## Statements

- [An automorphism preserving a finite spanning set has finite order](preserving-a-finite-spanning-set.md) — `LinearEquiv.isOfFinOrder_of_finite_of_span_eq_top_of_mapsTo`.
