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

- Prove that the elliptic curve $392c1$ over $K = \mathbb{Q}(\sqrt{-5})$, with $p = 3$, satisfies the hypotheses of the [lambda-invariant criterion](lambda-invariant-criterion-anticyclotomic-h10.md): good ordinary reduction at the [primes](../../primes-primality/prime-number.md) above $3$, a $\Lambda$-cotorsion Selmer group over the anticyclotomic $\mathbb{Z}_3$-extension with $\mu$-invariant $0$, positive rank over $K$, and $\lambda$-invariant equal to that rank (Ray and Weston, proof of Theorem 1.5).
- Prove that the elliptic curves $56b1$ and $392c1$ are $3$-congruent, that is, their $3$-torsion [subgroups](../../../GroupTheory/group-basics/subgroup.md) are isomorphic as $\operatorname{Gal}(\bar{\mathbb{Q}}/\mathbb{Q})$-modules (Ray and Weston, Section 5).
- Prove that, for $K = \mathbb{Q}(\sqrt{-5})$ and $p = 3$, the $3$-primary Selmer group of $56b1$ over the anticyclotomic $\mathbb{Z}_3$-extension of $K$ is $\Lambda$-cotorsion with $\mu$-invariant $0$ if and only if that of $392c1$ is, and that in this case the $\lambda$-invariant of $392c1$ exceeds that of $56b1$ by $2$ (Ray and Weston, Section 5).
- Prove that if an elliptic curve $E$ over $K$ satisfies the hypotheses of the [lambda-invariant criterion](lambda-invariant-criterion-anticyclotomic-h10.md), then $\operatorname{rank} E(K_n) = \operatorname{rank} E(K)$ for every $n \ge 0$ (Ray and Weston, proof of Theorem 4.1).
- Prove that $\mathbb{Z}$ is Diophantine over $\mathcal{O}_K$ when $K$ is imaginary quadratic (used without proof in Ray and Weston, proof of Theorem 4.1).
- Prove that if $F \subseteq L$ are number fields such that $\mathcal{O}_F$ is Diophantine over $\mathcal{O}_L$ and $\mathbb{Z}$ is Diophantine over $\mathcal{O}_F$, then $\mathbb{Z}$ is Diophantine over $\mathcal{O}_L$ (used without proof in Ray and Weston, Section 2.2, citing A. Shlapentokh, *Hilbert's tenth problem: Diophantine classes and extensions to global fields*, 2007, Theorem 2.1.15).

## Sources

- Anwesh Ray and Tom Weston, *Hilbert's tenth problem in anticyclotomic towers of number fields*, Trans. Amer. Math. Soc. 377 (2024), 3577–3597, https://doi.org/10.1090/tran/9147, read in the copy arXiv:2302.04157v2: the statement is Theorem 1.5 there, the general theorem is Theorem 1.4, and Shlapentokh's criterion is recalled as Theorem 1.2.
