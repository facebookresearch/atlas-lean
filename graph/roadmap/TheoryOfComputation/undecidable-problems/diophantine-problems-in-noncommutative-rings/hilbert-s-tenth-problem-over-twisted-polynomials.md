# Hilbert's tenth problem over twisted polynomial rings in positive characteristic is undecidable

For a power $q$ of a prime $p$ and a field $K$ containing $\mathbb{F}_q$, no algorithm decides whether a finite system of polynomial equations with coefficients in $\mathbb{F}_p\{\tau\}$ has a solution in the twisted polynomial ring $K\{\tau\}$, where $\tau a = a^q \tau$; the same holds over its division ring of fractions $K(\tau)$ with coefficients in $\mathbb{F}_p(\tau)$.

**Setting (Eggink).** Let $q$ be a power of a prime $p$ and $K$ a field containing $\mathbb{F}_q$. The *twisted polynomial ring* $K\{\tau\}$ consists of the polynomials $\sum_i a_i \tau^i$ with $a_i \in K$, with the usual addition and the multiplication determined by $\tau a = a^q \tau$ for $a \in K$. It satisfies the left Ore condition, and $K(\tau)$ denotes its left division ring of fractions. For a ring $R$ (not necessarily commutative) and a computable subring $R_0$ of coefficients, *Hilbert's tenth problem over $R$ with ring of coefficients $R_0$* asks for an algorithm that decides, given a finite system of polynomial equations in noncommuting variables with coefficients in $R_0$, whether it has a solution in $R$; equivalently, whether a positive existential sentence in the language of rings with constants for $R_0$ is true in $R$. The problem *has a negative answer* when no such algorithm exists.

**Theorem (Eggink).**

1. Hilbert's tenth problem over $K\{\tau\}$ with ring of coefficients $\mathbb{F}_p\{\tau\}$ has a negative answer.
2. Hilbert's tenth problem over $K(\tau)$ with ring of coefficients $\mathbb{F}_p(\tau)$ has a negative answer.

(Theorem 1.2.2 of arXiv:2410.03485v1, clauses 1 and 2, proved as Theorems 6.1.7 and 6.2.8 there. Those proofs use an $\mathbb{F}_q[T]$-field structure $\mathbb{F}_q[T] \to K$, fixed for Section 6 in the source's Notation section, which exists exactly when $K$ contains $\mathbb{F}_q$; the displayed theorem omits that hypothesis.)

The same paper shows that for $K = \mathbb{F}_{q^n}$ the recursively enumerable and the Diophantine subsets of $\mathbb{F}_{q^n}\{\tau\}$ coincide when the ring itself is the ring of coefficients, and reduces Hilbert's tenth problem over the twisted power series and Laurent series rings to that over $\mathbb{F}_q[[T]]$ and $\mathbb{F}_q((T))$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recursively enumerable set over a polynomial ring over a finite field is Diophantine](../../../NumberTheory/function-fields/undecidability-in-function-fields/recursively-enumerable-sets-over-fq-t-diophantine.md)
- [Hilbert's tenth problem is undecidable over function fields of positive characteristic not containing the algebraic closure of a finite field](../../../NumberTheory/function-fields/undecidability-in-function-fields/h10-over-function-fields-without-fp-bar.md)
- [The halting problem is recognizable by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [The Carlitz module identifies F_q[T] with the centralizer of τ in a twisted polynomial ring](centralizer-of-tau-in-twisted-polynomials.md)
- [The Carlitz module identifies F_q(T) with the centralizer of τ in the twisted division ring](centralizer-of-tau-in-twisted-fractions.md)

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:[10.1016/j.apal.2026.103745](https://doi.org/10.1016/j.apal.2026.103745); read as arXiv:2410.03485v1 ([arXiv](https://arxiv.org/abs/2410.03485v1)): the definitions and Theorem 1.2.2 of the introduction, the Notation section (the $\mathbb{F}_q[T]$-field structure of $K$ in Section 6), the definition of Hilbert's tenth problem over a ring with a language in Section 5, and Theorems 6.1.7 and 6.2.8 and Lemma 6.2.4 in Section 6, in the numbering of that version.
