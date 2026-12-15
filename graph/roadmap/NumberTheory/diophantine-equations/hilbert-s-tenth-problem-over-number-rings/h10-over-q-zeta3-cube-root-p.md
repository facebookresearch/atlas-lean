# Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for five sixths of primes

For a set of primes $p$ of natural density $5/6$, Hilbert's tenth problem over the ring of integers of $\mathbb{Q}(\zeta_3, \sqrt[3]{p})$ is undecidable: no algorithm decides whether a polynomial equation with coefficients in that ring has a solution in it.

Let $\zeta_3$ be a primitive cube root of unity and, for a prime $p$, let $L_p = \mathbb{Q}(\zeta_3, \sqrt[3]{p})$, a number field of degree $6$ over $\mathbb{Q}$, with ring of integers $\mathcal{O}_{L_p}$.

**Theorem (Jha–Kundu–Majumdar).** There is a set $\mathcal{P}$ of prime numbers of natural density $5/6$ among the primes such that for every $p \in \mathcal{P}$, Hilbert's tenth problem over $\mathcal{O}_{L_p}$ is undecidable.

Conventions: natural density among the primes means $\lim_{X \to \infty} \#\{p \le X : p \in \mathcal{P}\} / \#\{p \le X\} = 5/6$; Hilbert's tenth problem over $\mathcal{O}_{L_p}$ takes polynomials with coefficients in $\mathcal{O}_{L_p}$. The source describes $\mathcal{P}$ explicitly through congruence and rank conditions on Mordell curves; the statement here keeps only the density.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for primes p ≡ 2, 4, 5, 7 mod 9](h10-over-q-zeta3-cube-root-p-for-p-2-4-5-7-mod-9.md)
- [Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for density one of the primes p ≡ 8 mod 9](h10-over-q-zeta3-cube-root-p-for-density-one-of-p-8-mod-9.md)
- [Prime number theorem in arithmetic progressions](../../distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/prime-number-theorem-arithmetic-progress.md)
- [Prime number theorem](../../distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Sources

- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; Theorem A, restated as Theorem 3.3 of arXiv:2412.04253v2.
