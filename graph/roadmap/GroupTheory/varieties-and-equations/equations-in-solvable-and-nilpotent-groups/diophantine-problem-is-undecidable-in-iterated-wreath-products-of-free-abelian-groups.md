# The Diophantine problem is undecidable in iterated wreath products of free abelian groups

For all $m, n \ge 1$, no algorithm decides whether a finite system of equations has a solution in the restricted wreath product $\mathbb{Z}^m \wr \mathbb{Z}^n$, and the same holds for every right-iterated wreath product of nontrivial free abelian groups of finite rank.

For groups $A$ and $B$, let $B \wr A$ be the restricted wreath product $\big(\bigoplus_{a \in A} B\big) \rtimes A$. For groups $A_1, \dots, A_k$ with $k \ge 2$, the right-iterated wreath product is defined by $\mathrm{IWP}_R(A_2, A_1) = A_2 \wr A_1$ and $\mathrm{IWP}_R(A_k, \dots, A_1) = A_k \wr \mathrm{IWP}_R(A_{k-1}, \dots, A_1)$. The *Diophantine problem* of a finitely generated group $G$ asks, given a finite system of equations with constants from $G$, whether it has a solution in $G$.

**Theorem (Kharlampovich and Miasnikov).**

1. For all $m, n \ge 1$, the Diophantine problem in $\mathbb{Z}^m \wr \mathbb{Z}^n$ is undecidable (Theorem 4.2 of arXiv:2502.09442v1).
2. If $A_1, \dots, A_k$, $k \ge 2$, are nontrivial free abelian groups of finite rank, then the Diophantine problem in $\mathrm{IWP}_R(A_k, \dots, A_1)$ is undecidable (Theorem 4.3).
3. If the Diophantine problem in a group $H$ is undecidable, then it is undecidable in $K \wr H$ whenever $K$ is abelian, and whenever $K$ is finite and $H$ is torsion-free (Theorem 3.1).

The case $m = n = 1$ of clause 1 is the undecidability of [systems of equations in $\mathbb{Z} \wr \mathbb{Z}$](systems-of-equations-undecidable-z-wr-z.md), first proved by Myasnikov and Romanovskii (stated as the undecidability of the universal theory with constants) and also by Dong, with a different argument. The source recalls that the full first-order theory of a finitely generated solvable group is decidable exactly when the group is virtually abelian (Ershov, Romanovskii, Noskov); the Diophantine problem concerns only finite systems of equations with constants.

Clause 1 is [its own page](diophantine-problem-in-z-m-wr-z-n-is-undecidable.md) and clause 3 is on [the page on wreath products with abelian or finite base](diophantine-problem-in-wreath-products-with-abelian-or-finite-base.md); clause 2 follows from them by induction on $k$, since $\mathrm{IWP}_R(A_k, \dots, A_1) = A_k \wr \mathrm{IWP}_R(A_{k-1}, \dots, A_1)$ with $A_k$ abelian (proof of Theorem 4.3).

## Depends on

- [Group](../../group-basics/group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [The Diophantine problem in Z^m wr Z^n is undecidable](diophantine-problem-in-z-m-wr-z-n-is-undecidable.md)
- [The Diophantine problem passes to wreath products with abelian or finite base](diophantine-problem-in-wreath-products-with-abelian-or-finite-base.md)

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: Theorems 3.1, 4.1, 4.2 and 4.3, Corollary 3, the definition of iterated wreath products in Section 4.3 and the introduction, in the numbering of arXiv:2502.09442v1.
