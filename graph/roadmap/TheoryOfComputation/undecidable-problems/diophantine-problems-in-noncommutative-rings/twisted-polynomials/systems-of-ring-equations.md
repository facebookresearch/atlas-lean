# Finite systems of equations in a ring with named constants

Let $R$ be an associative ring with identity, not necessarily commutative. Fix a finite list of elements of $R$ as named constants, in addition to $0$ and $1$. A ring term is built from these constants and variables using addition and multiplication, in the indicated order. A finite system is a conjunction of equalities between pairs of such terms. A solution assigns elements of $R$ to the variables and makes every equality true.

Hilbert’s tenth problem in this language asks whether there is an algorithm that, on input a finite system, decides whether it has a solution in $R$. The input names the constants by symbols; the elements of the solution need not have computable codes.

## Depends on

- [Ring with identity](../../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, §1.1, §3 (conventions), Definition 5.0.1 and the introduction to Definition 5.0.4.
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), Definitions 2.2.1 and 4.1.7 (the systems version, not its single-relation variant).
