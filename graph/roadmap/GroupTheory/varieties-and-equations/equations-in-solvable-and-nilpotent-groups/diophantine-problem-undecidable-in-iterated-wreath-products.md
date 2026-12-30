# The Diophantine problem is undecidable in iterated wreath products of free abelian groups

For all $m, n \ge 1$, no algorithm decides whether a finite system of equations has a solution in the restricted wreath product $\mathbb{Z}^m \wr \mathbb{Z}^n$, and the same holds for every right-iterated wreath product of nontrivial free abelian groups of finite rank.

For groups $A$ and $B$, let $B \wr A$ be the [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md) $\big(\bigoplus_{a \in A} B\big) \rtimes A$, and let $\mathrm{IWP}_R(A_k, \dots, A_1)$ be the [right-iterated restricted wreath product](right-iterated-restricted-wreath-product.md) of groups $A_1, \dots, A_k$, $k \ge 2$. The *Diophantine problem* of a [finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) $G$ asks whether a given finite list of [equations](../equationally-noetherian-groups/solutions-2.md), with constants from $G$ written as words in a fixed finite generating set of $G$, can be satisfied by some assignment of elements of $G$ to its variables. A system is a finite list of words over the generators, the variables and their inverses, and such lists are coded by natural numbers through a standard primitive-recursive coding. The problem is *undecidable* when the set of codes of the solvable systems is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

**Theorem (Kharlampovich and Miasnikov).**

1. For all $m, n \ge 1$, the Diophantine problem in $\mathbb{Z}^m \wr \mathbb{Z}^n$ is undecidable (Theorem 4.2 of the source).
2. If $k \ge 2$ and $A_i \cong \mathbb Z^{m_i}$ with $m_i \ge 1$ for $i = 1, \dots, k$, then the Diophantine problem in $\mathrm{IWP}_R(A_k, \dots, A_1)$ is undecidable (Theorem 4.3).

## Remarks

The source's claims beyond the statement above.

- Myasnikov and Romanovskii proved in 2012 that the Diophantine problem is undecidable in the iterated wreath products of $k \ge 2$ infinite cyclic groups, in particular in [$\mathbb{Z} \wr \mathbb{Z}$](systems-of-equations-undecidable-z-wr-z.md), stating the result as the undecidability of their universal theories with constants; Dong later proved the case of $\mathbb{Z} \wr \mathbb{Z}$ by a different argument (§1, p. 2).
- By contrast, Chapuis showed that iterated wreath products of free abelian groups have decidable universal theories when no constants are allowed (§1, p. 2).
- A finitely generated solvable group has a decidable first-order theory exactly when it is virtually abelian, by results of Ershov, Romanovskii and Noskov (§1, p. 1).

## Depends on

- [Group](../../group-basics/group.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Right-iterated restricted wreath product](right-iterated-restricted-wreath-product.md)
- [A restricted wreath product of finitely generated groups is finitely generated](restricted-wreath-product-of-finitely-generated-groups.md), so that the Diophantine problems in the statement are defined
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [Polynomial equations over the integers reduce to equations in free abelian wreath products](integer-polynomial-equations-reduce-to-free-abelian-wreath-products.md), for clause 1.
- [Hilbert's tenth problem over the integers is undecidable](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md), for clause 1.
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The Diophantine problem stays undecidable in wreath products with abelian or finite base](diophantine-problem-in-wreath-products-with-abelian-or-finite-base.md), for clause 2.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: Theorems 4.2 and 4.3 and their proofs, §4.2–4.3, p. 13; and the introduction, pp. 1–2.
