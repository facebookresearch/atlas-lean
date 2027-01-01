# Undecidability with addition, 1 and poor man's multiplication

Let $Q\subseteq\mathbb Z^4$ be a relation satisfying both of the following conditions.

1. Every tuple in $Q$ has the form $(m,km,\ell m,k\ell m)$ for some integers $m,k,\ell$.
2. For each finite set $F\subseteq\mathbb Z^2$ there exists a nonzero integer $m$, common to all the pairs in $F$, such that

    $$
    (m,km,\ell m,k\ell m)\in Q\qquad\text{for every }(k,\ell)\in F.
    $$

The first condition allows $m=0$. The second requires a nonzero witness even for the empty set and allows pairs with zero or negative coordinates.

**Proposition 2.1 (Konieczny).** The first-order theory of $(\mathbb Z;+,1,Q)$ is undecidable. No algorithm decides the truth of every sentence with addition, the constant $1$ and the four-place predicate interpreted by this fixed $Q$.

## Remarks

The source's claims beyond the statement above.

For $m\ne 0$, Konieczny writes $a\times_m b=c$ when $(m,a,b,c)\in Q$. Whenever the product is defined, its value is $ab/m$. The proof uses these partial products to reduce [solvability of polynomial equations over the integers](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) to truth in this structure (§2, pp. 1:6–1:7).

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Deciding membership in a set of sentences](../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the integers is undecidable even with eleven unknowns and bounded degree](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z-with-eleven-unknowns.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §2, p. 1:6, (Q1), (Q2), Proposition 2.1 and the following paragraph; proof of Proposition 2.1, p. 1:7. The name “poor man's multiplication” is from the opening of §2 ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
