# Positivity of twisted matrix moments over commutative polynomial rings is undecidable

For all large enough $s$ and $d$ there is a fixed matrix $M$ of size $s$ over $\mathbb{Z}[x_1, \dots, x_d]$ such that no algorithm decides, given a matrix $A$ of size $s$ over $\mathbb{Z}[x_1, \dots, x_d]$, whether every $\operatorname{tr}(A^n M)$ with $n \ge 1$ has nonnegative coefficients.

**Theorem (De les Coves, Graf, Klingler and Netzer).** For $s$ and $d$ large enough and a suitably chosen fixed matrix $M \in \operatorname{Mat}_s(\mathbb{Z}[x_1, \dots, x_d])$, it is undecidable, given $A \in \operatorname{Mat}_s(\mathbb{Z}[x_1, \dots, x_d])$, whether $\operatorname{tr}(A^n M) \in \mathcal{P}_{\mathrm{coeff}}$ for all $n \ge 1$, where $\mathcal{P}_{\mathrm{coeff}}$ is the set of [polynomials with nonnegative coefficients](moment-membership-problem.md) (Theorem 20, about Problem 19, of arXiv:2404.15053v2).

## Remarks

The source's claims beyond the statement above. Theorem 20 shows that positivity of linear recurrence sequences over $\mathbb{Z}[x_1, \dots, x_d]$ is undecidable in general.

## Depends on

- [Moments of a matrix and the moment membership problem](moment-membership-problem.md): the set $\mathcal{P}_{\mathrm{coeff}}$.
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Polynomial values as coefficients of twisted matrix moments](polynomial-values-as-coefficients-of-twisted-matrix-moments.md): the fixed matrix $M$, and a matrix $A$ whose twisted moments list the values of a given polynomial on $\mathbb N^d$.
- [Nonnegativity of integer polynomials on the natural numbers is undecidable in bounded degree](../diophantine-sets-and-hilbert-s-tenth-problem/nonnegativity-of-polynomials-on-natural-numbers-is-undecidable.md), with the number of variables and the degree fixed.

## Sources

- Bell, Halava, Harju, Karhumäki and Potapov, *International Journal of Algebra and Computation* 18:1231–1241, 2008 (not read; unverified).
- G. De les Coves, J. Graf, A. Klingler and T. Netzer, "Positive moments forever: Undecidable and decidable cases", *Linear Algebra and its Applications* 722:255–275, 2025, doi:[10.1016/j.laa.2025.05.015](https://doi.org/10.1016/j.laa.2025.05.015); read as arXiv:2404.15053v2 ([arXiv](https://arxiv.org/abs/2404.15053v2)), whose numbering is used (one global counter): the moment membership problem of Section 2, Lemma 16, Theorems 20, 22 and 24 in Section 4, and the conclusion.

The two steps linked under Proof depends on are derived here, from the undecidability of Hilbert's tenth problem.
