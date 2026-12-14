# The Diophantine problem passes to wreath products with abelian or finite base

The *Diophantine problem* of a finitely generated group $G$ asks, given a finite system of equations with constants from $G$, whether it has a solution in $G$. Let $H$ and $K$ be groups such that the Diophantine problem in $H$ is undecidable. If $K$ is abelian, or if $K$ is finite and $H$ is torsion-free, then the Diophantine problem in the restricted wreath product $K \wr H$ is undecidable.

In both cases the base group $N$, the normal closure of $K$, is definable by equations: when $K$ is abelian it is the centralizer of any nontrivial element of $K$, and when $K$ is finite of order $n$ and $H$ is torsion-free it is the set of solutions of $x^n = 1$. Then $H \cong (K \wr H)/N$ is interpretable by equations in $K \wr H$.

## Depends on

- [Group](../../group-basics/group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The quotient by a normal subgroup definable by equations is interpretable by equations](quotient-by-a-normal-subgroup-definable-by-equations.md)
- [Interpretability by equations reduces the Diophantine problem](interpretability-by-equations-reduces-the-diophantine-problem.md)

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>, in the numbering of that version: Section 2.1, property 3) and its proof (the centralizer of a nontrivial element of an abelian base), and Section 3.2, Theorem 3.1 and its proof.
