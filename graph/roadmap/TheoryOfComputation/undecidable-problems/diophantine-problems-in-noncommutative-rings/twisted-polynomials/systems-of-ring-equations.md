# Finite systems of equations in a ring with named constants

Let $R$ be an associative ring with identity, not necessarily commutative. Fix a finite list of elements of $R$ as named constants, in addition to $0$ and $1$. A ring term is built from these constants and variables using addition and multiplication, in the indicated order. A finite system is a conjunction of equalities between pairs of such terms. A solution assigns elements of $R$ to the variables and makes every equality true.

Hilbert’s tenth problem in this language asks whether an algorithm can decide solvability of these systems. Eggink takes this problem to exist when a computably presented subring contains all the named constants and each of its elements has a Diophantine singleton in $R$: a finite system with auxiliary variables defines that element alone in one designated coordinate. The unknowns range over $R$, not just this subring.

## Depends on

- [Diophantine sets in an interpreted language](diophantine-sets-in-an-interpreted-language.md)
- [Ring with identity](../../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), §1.1, §3 (ring and language conventions), Definition 5.0.1, Notation 5.0.2 and Definition 5.0.4.
