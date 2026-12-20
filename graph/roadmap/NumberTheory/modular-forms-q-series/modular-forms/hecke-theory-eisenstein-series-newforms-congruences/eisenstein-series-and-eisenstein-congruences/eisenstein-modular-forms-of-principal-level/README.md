# Eisenstein modular forms of principal level

Let $N$ be a positive integer, $k$ an integer at least $3$, and $a=(a_1,a_2)$ a pair of residue classes modulo $N$. The Eisenstein modular form attached to $a$ has weight $k$ for the principal congruence subgroup $\Gamma(N)$, the matrices in $\mathrm{SL}_2(\mathbb Z)$ congruent to the identity modulo $N$. Its value at $z$ in the upper half-plane is the sum of $(cz+d)^{-k}$ over integer pairs $(c,d)$ with $\gcd(c,d)=1$ and $(c,d)\equiv a\pmod N$. An empty set of pairs gives the zero form.

## Idea

Multiplying a primitive row $(c,d)$ by a determinant-one integer matrix permutes primitive rows. If the matrix belongs to $\Gamma(N)$, it also preserves the chosen residue class. Reindexing the sum gives the weight-$k$ transformation law. Local uniform convergence gives holomorphy, and boundedness after changing the cusp supplies the other analytic condition for a modular form.

## Statements

- [An Eisenstein modular form attached to a residue class](an-eisenstein-modular-form-attached-to-a-residue.md) — `ModularForm.eisensteinSeriesMF`.

## In Mathlib

- [`eisensteinSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/Defs.lean#L202 "eisensteinSeries") — the underlying function is the sum over primitive pairs in the chosen residue class.
- [`EisensteinSeries.eisensteinSeries_slash_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/Defs.lean#L204 "EisensteinSeries.eisensteinSeries_slash_apply") — a slash transformation changes the residue class by right multiplication.
