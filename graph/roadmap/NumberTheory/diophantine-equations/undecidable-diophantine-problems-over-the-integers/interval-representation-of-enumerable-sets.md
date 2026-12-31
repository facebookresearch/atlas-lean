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
- [An interval test for sparse base expansions](sparse-base-digits-interval-test.md), for the code $b$ of the witnesses to a base that is a polynomial in $a$ and $c$
- [An interval test for a polynomial zero using base encoding](polynomial-zero-base-interval-test.md), for the equation satisfied by the coded witnesses

## Related results

- [A signed-digit test for a Diophantine zero](signed-digit-test-for-a-diophantine-zero.md), another interval test for a zero
- [Two nonnegative parameters represent enumerable sets by intervals](two-parameter-interval-representation-of-enumerable-sets.md), with intervals no longer than their moduli

## Sources

- Yu. V. Matiyasevich and J. Robinson, [*Two universal 3-quantifier representations of recursively enumerable sets*](https://arxiv.org/pdf/0802.1052v1#page=7), Teoriya Algorifmov i Matematicheskaya Logika, Moscow, 1974, pp. 112–123, read in the English translation arXiv:0802.1052v1, §§1–2, conventions and formula (1), pp. 1–2; §5, Theorem 1 and proof, pp. 7–8.
- Z.-W. Sun, [*Mixed quantifier prefixes over Diophantine equations with integer variables*](https://doi.org/10.1007/s11424-024-4159-z), J. Syst. Sci. Complex. 38 (2025), 2226–2251, read in the copy [arXiv:2103.08302v3](https://arxiv.org/pdf/2103.08302v3#page=3), §1, pp. 2–3, for recursive enumerability.
