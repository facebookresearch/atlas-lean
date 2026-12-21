# Jacobi sums

Let $R$ be a finite commutative ring and $A$ a commutative ring. A multiplicative character $R\to A$ preserves multiplication and one and vanishes on nonunits. For multiplicative characters $\chi,\psi:R\to A$, define

$$J(\chi,\psi)=\sum_{x\in R}\chi(x)\psi(1-x).$$

## Idea

The input and its complement always add to one. Interchanging the two amounts to reindexing the finite sum by $x\mapsto1-x$.

## Statements

- [Pairing two multiplicative characters at complementary inputs](pairing-two-multiplicative-characters-at-complem.md) — `jacobiSum`.

## In Mathlib

- [`jacobiSum_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/JacobiSum/Basic.lean#L51 "jacobiSum_comm") — symmetry in the two characters.
