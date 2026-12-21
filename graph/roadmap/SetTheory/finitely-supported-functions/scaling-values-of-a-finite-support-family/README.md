# Scaling values of a finite-support family

Suppose each fibre of a family has a zero and a scalar multiplication operation satisfying $b\mathbin{\cdot}0=0$ for every scalar $b$. No monoid laws for the scalars are required. For a scalar $b$, a dependently typed finitely supported function $v$ and an index $i$, the value of $b$ acting on $v$ at $i$ is $b$ acting on $v(i)$.

## Idea

Scaling values cannot create a nonzero entry at a previously zero coordinate.

## Statements

- [Scaling values of a finite-support family (`DFinsupp.smul_apply`)](the-statement-in-detail.md).

## In Mathlib

- [The corresponding pointwise action with a single value type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/SMulWithZero.lean#L59 "Finsupp.smul_apply").
