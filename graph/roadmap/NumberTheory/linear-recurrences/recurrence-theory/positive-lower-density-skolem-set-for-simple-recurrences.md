# A Skolem set of positive lower density for nondegenerate simple recurrences

An integer linear recurrence sequence is **simple** if the characteristic polynomial of its minimal-order recurrence has no repeated roots. Here its characteristic roots are assumed nonzero, and **nondegenerate** means that no quotient of distinct characteristic roots is a root of unity. There exists a [Skolem set](universal-skolem-set-definition.md) $S$ for the class of nonzero, nondegenerate simple integer linear recurrence sequences with nonzero characteristic roots such that

$$\liminf_{N\to\infty}\frac{\#(S\cap\{1,\ldots,N\})}{N}>0.$$

The effective bound applies to zeros with indices in this fixed set $S$. This statement does not treat degenerate recurrences or decide whether there is a zero anywhere in $\mathbb N$. The identically zero input can be handled separately because $S$ is infinite.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

- [Prime number](../../primes-primality/prime-number.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [The Meissel–Mertens constant](../../distribution-of-primes/prime-number-theorem/mertens-theorems/meissel-mertens-constant.md)

## Expansion

State the set $S$ of Section 3. For a given index, account for the finite search over possible parameters and the membership conditions. Apply Proposition 4 to bound the zero indices in $S$ for a nonzero, nondegenerate simple input, then check the finitely many indices up to the bound. Use Theorem 7 for positive lower density of the same set. The effective reduction for degenerate inputs is not part of this statement.

- Define the iterated logarithm by $\log_1 x = \log x$ for $x > 0$ and, for $k \ge 2$, $\log_k x = \max\{1, \log_{k-1}(\log x)\}$ at every $x$ where $\log_{k-1}(\log x)$ is defined; thus $\log_2 x$ is defined for $x > 1$, $\log_3 x$ for $x > e$ and $\log_4 x$ for $x > e^e$ (Luca, Ouaknine and Worrell, 2022, Section 3).
- Define, for an integer $X \ge 16$ (so that $\log_2 X$, $\log_3 X$ and $\log_4 X$ are defined, since $e^e < 16$), a representation of an integer $n \in [X, 2X]$ as a triple $(q, P, a)$ of a [prime](../../primes-primality/prime-number.md) $q \in [\log_2 X, \sqrt{\log X}]$, a prime $P$ and an integer $a \in [\sqrt{\log X}/\log_3 X, 2\sqrt{\log X}/\log_3 X]$ with $n = Pq + a$, two representations $(q, P, a)$ and $(q', P', a')$ being called overlapping when $a + q = a' + q'$ or $a - q = a' - q'$ (Luca, Ouaknine and Worrell, 2022, Section 3).
- Define $S$ as the union over integers $X \ge 16$ of the sets $S(X)$ of the integers $n \in [X, 2X]$ that have more than $\log_4 X$ representations, no two of them overlapping (Luca, Ouaknine and Worrell, 2022, Section 3).
- Prove that a nondegenerate simple linear recurrence sequence $u$ with distinct characteristic roots $\alpha_1, \dots, \alpha_\ell$ satisfies $u_n = \sum_i C_i \alpha_i^n$ for constants $C_i$ in $K = \mathbb Q(\alpha_1, \dots, \alpha_\ell)$, which after multiplying $u$ by a suitable nonzero integer lie in the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) of $K$ (stated without proof in Luca, Ouaknine and Worrell, 2022, proof of Proposition 4).
- Prove that if $u_n = 0$ for some $n \in S(X)$ and $X$ exceeds a bound computable from $u$, then for every representation $(q, P, a)$ of $n$ some automorphism $\sigma$ of $K$ satisfies $\sum_i C_i \sigma(\alpha_i)^q \alpha_i^a = 0$ (Luca, Ouaknine and Worrell, 2022, proof of Proposition 4, Equations (3)–(6)).
- Prove that for every automorphism $\sigma$ of $K$, every set of pairwise non-overlapping integer solutions $(q, a)$ of $\sum_i C_i \sigma(\alpha_i)^q \alpha_i^a = 0$ has at most $B$ elements, for a bound $B$ computable from $u$ (Luca, Ouaknine and Worrell, 2022, proof of Proposition 4, Cases (i)–(iii)).
- Prove that $\sum 1/q \sim \log_3 X$ as $X \to \infty$, the sum running over the [primes](../../primes-primality/prime-number.md) $q \in [\log_2 X, \sqrt{\log X}]$ (Luca, Ouaknine and Worrell, 2022, Proposition 6).

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1 for the definitions of simple and nondegenerate recurrences, Section 3 for $S$, Section 4 Proposition 4 for the exact effective bound on nondegenerate simple inputs, and Section 5 Theorem 7 for the density of $S$.
