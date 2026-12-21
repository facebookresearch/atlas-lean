# Gauss sums of characters

Let $R$ be a finite commutative ring and $A$ a commutative ring. A multiplicative character $R\to A$ preserves multiplication and one and vanishes on nonunits. Given a multiplicative character $\chi$ and an additive character $\psi:R\to A$ (so $\psi(0)=1$ and $\psi(x+y)=\psi(x)\psi(y)$), their Gauss sum is

$$G(\chi,\psi)=\sum_{x\in R}\chi(x)\psi(x).$$

## Idea

The two factors respond to different operations on the same variable. Multiplying the input by a unit permutes the summands, making a change of additive character comparable with a multiplicative scalar.

## Statements

- [Pairing additive and multiplicative characters in a sum](pairing-additive-and-multiplicative-characters-i.md) — `gaussSum`.

## In Mathlib

- [`gaussSum_mulShift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/GaussSum.lean#L76 "gaussSum_mulShift") — effect of a unit shift of the additive character.
- [`gaussSum_mulShift_of_isPrimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/DirichletCharacter/GaussSum.lean#L59 "gaussSum_mulShift_of_isPrimitive") — the shift formula for primitive Dirichlet characters.
