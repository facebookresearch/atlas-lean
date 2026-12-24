# An interval representation of recursively enumerable sets

Let $A\subseteq\mathbb N=\{0,1,\ldots\}$ be recursively enumerable, meaning that it is the domain of a partial computable function. There are a finite number $m$ of triples of polynomials $P_i,D_i,Q_i\in\mathbb Z[a,b,c]$ such that, for every $a\in\mathbb N$,

$$
a\in A\quad\Longleftrightarrow\quad
\exists b,c\in\mathbb N\ \bigwedge_{i=1}^m\ \exists d_i\in\mathbb N\quad
P_i(a,b,c)< D_i(a,b,c)d_i < Q_i(a,b,c).
$$

The two outer witnesses are shared by the whole conjunction. The multiplier $d_i$ is chosen separately for each interval.

## Depends on

- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Sparse witness polynomials for Diophantine representations](sparse-witness-polynomials.md)
- [A signed-digit test for a Diophantine zero](signed-digit-test-for-a-diophantine-zero.md)

## Expansion

Normalize the coefficients of a Diophantine polynomial as in (8), then choose the base from a common bound on its witnesses. Separate the test for a legal sparse code in Lemma 2 from the signed-digit test in Lemma 1. Check the conversion of each constraint into an open interval with a nonnegative multiplier, including a lower bound for the signed quotient before shifting it.

## Sources

- Yu. V. Matiyasevich and J. Robinson, [*Two universal 3-quantifier representations of recursively enumerable sets*](https://arxiv.org/pdf/0802.1052v1#page=7), Teoriya Algorifmov i Matematicheskaya Logika, Moscow, 1974, pp. 112–123, read in the English translation arXiv:0802.1052v1, §§1–2, conventions and formula (1), pp. 1–2; §5, Theorem 1 and proof, pp. 7–8.
- Z.-W. Sun, [*Mixed quantifier prefixes over Diophantine equations with integer variables*](https://doi.org/10.1007/s11424-024-4159-z), J. Syst. Sci. Complex. 38 (2025), 2226–2251, read in the copy [arXiv:2103.08302v3](https://arxiv.org/pdf/2103.08302v3#page=3), §1, pp. 2–3, for recursive enumerability.
