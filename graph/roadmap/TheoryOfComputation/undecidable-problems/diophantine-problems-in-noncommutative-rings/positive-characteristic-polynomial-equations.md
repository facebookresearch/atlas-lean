# Undecidability of polynomial systems in positive characteristic

Let $K$ be a field of characteristic $p>0$ and $t$ an indeterminate. No algorithm decides, for every finite system of polynomial equations with coefficients in $\mathbb F_p[t]$, whether it has a simultaneous solution in $K[t]$. The input names $t$, and coefficients in the solutions need not belong to $\mathbb F_p$.

## Proof sketch

Apply Theorem 1.4 of Garcia-Fritz and Pasten to the singleton collection consisting of $K$ with its trivial absolute value. As the authors note in the introduction, the ring of entire functions for this absolute value is precisely $K[t]$. Their input is a system with coefficients in $\mathbb Z[t]$, which are reduced modulo $p$ before the system is solved. These reduced coefficients lie in $\mathbb F_p[t]$.

For comparison, the [existential theory of polynomial rings](../../../NumberTheory/function-fields/undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md) allows negations as well as equations.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- N. Garcia-Fritz and H. Pasten, [“Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic”](https://doi.org/10.1016/j.jnt.2015.04.018), *Journal of Number Theory* 156 (2015), 368–393; [arXiv:1411.7109v1](https://arxiv.org/pdf/1411.7109v1), §1 (the trivial absolute value) and Theorem 1.4 (systems of equations).
