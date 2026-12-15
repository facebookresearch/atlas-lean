# Hilbert's tenth problem is undecidable over the rings of integers of the anticyclotomic Z3-tower of Q(√−5)

Let $K = \mathbb{Q}(\sqrt{-5})$ and let $K_n$ be the $n$-th layer of the anticyclotomic $\mathbb{Z}_3$-extension of $K$. For every $n \ge 0$, $\mathbb{Z}$ is Diophantine over the ring of integers of $K_n$, so Hilbert's tenth problem over it is undecidable.

Let $K$ be an imaginary quadratic field and $p$ an odd prime. A $\mathbb{Z}_p$-*extension* of $K$ is an infinite Galois extension $K_\infty / K$ with $\operatorname{Gal}(K_\infty / K) \cong \mathbb{Z}_p$ as topological groups; its $n$-th layer is the subfield $K_n$ with $\operatorname{Gal}(K_n / K) \cong \mathbb{Z} / p^n \mathbb{Z}$, so $[K_n : K] = p^n$. The *anticyclotomic* $\mathbb{Z}_p$-extension is the unique $\mathbb{Z}_p$-extension of $K$ that is Galois over $\mathbb{Q}$ with non-abelian pro-dihedral Galois group over $\mathbb{Q}$. An extension of number fields $L / F$ is *integrally Diophantine* when $\mathcal{O}_F$ is a Diophantine subset of $\mathcal{O}_L$.

**Theorem (Ray–Weston).** Let $K = \mathbb{Q}(\sqrt{-5})$ and, for $n \ge 0$, let $K_n$ be the $n$-th layer of the anticyclotomic $\mathbb{Z}_3$-extension of $K$. Then for every $n \ge 0$, the extension $K_n / \mathbb{Q}$ is integrally Diophantine: $\mathbb{Z}$ is a Diophantine subset of $\mathcal{O}_{K_n}$. Consequently Hilbert's tenth problem over $\mathcal{O}_{K_n}$ is undecidable.

Conventions: the fields $K_n$ for $n > 0$ are totally imaginary, not abelian over $\mathbb{Q}$, with $3^n$ complex places, so earlier criteria do not cover them. The source proves a general theorem for an imaginary quadratic field $K$ and an odd prime $p$ split in $K$, under explicit conditions on a pair of $p$-congruent elliptic curves over $K$, and obtains this case from the curve $56b1$, which has rank $0$ over $K$, with the positive-rank partner $392c1$ (Section 5 of the source).

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The ring of p-adic integers](../../p-adic-numbers/p-adic-integers.md)
- [Topological group](../../../Topology/topological-groups/topological-group.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Lambda-invariant criterion for Hilbert's tenth problem over anticyclotomic layers](lambda-invariant-criterion-anticyclotomic-h10.md)

## Expansion

- Prove that for an imaginary quadratic field $K$ and an odd prime $p$ split in $K$, the conditions on the pair of $p$-congruent elliptic curves $E_1$ and $E_2$ in Theorem 1.4 imply a negative answer to Hilbert's tenth problem over $\mathcal{O}_{K_n}$ for every $n \ge 0$ (Ray and Weston, Section 4).
- Prove that the curves $56b1$ and $392c1$ over $\mathbb{Q}(\sqrt{-5})$ with $p = 3$ satisfy the conditions of Theorem 1.4 (verified by computer in Ray and Weston, Section 5).

## Sources

- Anwesh Ray and Tom Weston, *Hilbert's tenth problem in anticyclotomic towers of number fields*, Trans. Amer. Math. Soc. 377 (2024), 3577–3597, https://doi.org/10.1090/tran/9147, read in the copy arXiv:2302.04157v2: the statement is Theorem 1.5 there, the general theorem is Theorem 1.4, and Shlapentokh's criterion is recalled as Theorem 1.2.
