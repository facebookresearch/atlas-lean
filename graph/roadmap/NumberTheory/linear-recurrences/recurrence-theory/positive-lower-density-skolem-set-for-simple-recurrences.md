# A Skolem set of positive lower density for nondegenerate simple recurrences

An integer linear recurrence sequence is **simple** if the characteristic polynomial of its minimal-order recurrence has no repeated roots. Here its characteristic roots are assumed nonzero, and **nondegenerate** means that no quotient of distinct characteristic roots is a root of unity. There exists a [Skolem set](universal-skolem-set-definition.md) $S$ for the class of nonzero, nondegenerate simple integer linear recurrence sequences with nonzero characteristic roots such that

$$\liminf_{N\to\infty}\frac{\#(S\cap\{1,\ldots,N\})}{N}>0.$$

The effective bound applies to zeros with indices in this fixed set $S$. This statement does not treat degenerate recurrences or decide whether there is a zero anywhere in $\mathbb N$. The identically zero input can be handled separately because $S$ is infinite.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [The Skolem problem](the-skolem-problem.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

- Define the iterated logarithm by $\log_1 x = \log x$ and $\log_k x = \max\{1, \log_{k-1}(\log x)\}$ for $k \ge 2$ and $x > 0$ (Luca, Ouaknine and Worrell, 2022, Section 3).
- Define, for an integer $X \ge 1$, a representation of an integer $n \in [X, 2X]$ as a triple $(q, P, a)$ of a [prime](../../primes-primality/prime-number.md) $q \in [\log_2 X, \sqrt{\log X}]$, a prime $P$ and an integer $a \in [\sqrt{\log X}/\log_3 X, 2\sqrt{\log X}/\log_3 X]$ with $n = Pq + a$, two representations $(q, P, a)$ and $(q', P', a')$ being called overlapping when $a + q = a' + q'$ or $a - q = a' - q'$ (Luca, Ouaknine and Worrell, 2022, Section 3).
- Define $S$ as the union over integers $X \ge 1$ of the sets $S(X)$ of the integers $n \in [X, 2X]$ that have more than $\log_4 X$ representations, no two of them overlapping (Luca, Ouaknine and Worrell, 2022, Section 3).
- Prove that membership of a given integer in $S$ is decidable (used without proof in Luca, Ouaknine and Worrell, 2022, Section 4).
- Prove that a nondegenerate simple linear recurrence sequence $u$ with distinct characteristic roots $\alpha_1, \dots, \alpha_\ell$ satisfies $u_n = \sum_i C_i \alpha_i^n$ for constants $C_i$ in $K = \mathbb Q(\alpha_1, \dots, \alpha_\ell)$, which after multiplying $u$ by a suitable nonzero integer lie in the ring of integers of $K$ (stated without proof in Luca, Ouaknine and Worrell, 2022, proof of Proposition 4).
- Prove that for nonzero $\alpha_i, \beta_i, C_i$ ($i \le \ell$) in a number field of degree $d$ such that the system $\alpha_i^{z_1}\beta_i^{z_2} = \alpha_j^{z_1}\beta_j^{z_2}$ ($i, j \le \ell$) has no nonzero integer solution, the equation $\sum_i C_i \alpha_i^{x_1}\beta_i^{x_2} = 0$ has at most $2^{35\ell^2} d^{6\ell^2}$ integer solutions $(x_1, x_2)$ for which no proper subsum vanishes (used without proof in Luca, Ouaknine and Worrell, 2022, Theorem 3, citing Schlickewei and Schmidt, *The number of solutions of polynomial-exponential equations*, 2000).
- Prove that if $u_n = 0$ for some $n \in S(X)$ and $X$ exceeds a bound computable from $u$, then for every representation $(q, P, a)$ of $n$ some automorphism $\sigma$ of $K$ satisfies $\sum_i C_i \sigma(\alpha_i)^q \alpha_i^a = 0$ (Luca, Ouaknine and Worrell, 2022, proof of Proposition 4, Equations (3)–(6)).
- Prove that for every automorphism $\sigma$ of $K$, every set of pairwise non-overlapping integer solutions $(q, a)$ of $\sum_i C_i \sigma(\alpha_i)^q \alpha_i^a = 0$ has at most $B$ elements, for a bound $B$ computable from $u$ (Luca, Ouaknine and Worrell, 2022, proof of Proposition 4, Cases (i)–(iii)).
- Prove that whenever $E = |a_1 a_2 (a_1 b_2 - a_2 b_1)| \ne 0$, the number of $t \le X$ for which $a_1 t + b_1$ and $a_2 t + b_2$ are both [prime](../../primes-primality/prime-number.md) is $\ll X E/((\log X)^2 \varphi(E))$, with an implied constant independent of $a_1, a_2, b_1, b_2$ (used without proof in Luca, Ouaknine and Worrell, 2022, Theorem 5, citing Halberstam and Richert, *Sieve methods*, 1974, Chapter 2.6, Theorem 2.3).
- Prove that $\sum_{p \le t} 1/p = \log\log t + c + O(1/\log t)$ for all $t \ge 2$, with an absolute constant $c$ and $p$ ranging over primes (used without proof in Luca, Ouaknine and Worrell, 2022, proof of Proposition 6, citing Baker, *A comprehensive course in number theory*, 2012, Theorem 13.6).
- Prove that $\sum 1/q \sim \log_3 X$ as $X \to \infty$, the sum running over the primes $q \in [\log_2 X, \sqrt{\log X}]$ (Luca, Ouaknine and Worrell, 2022, Proposition 6).
- Prove that $\sum_{k \le n} k/\varphi(k) \ll n$ (used without proof in Luca, Ouaknine and Worrell, 2022, Section 5, Equation (7), citing Baker, *A comprehensive course in number theory*, 2012, Exercise 2.10(xii)).

The effective reduction for degenerate inputs is not part of this statement.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1 for the definitions of simple and nondegenerate recurrences, Section 3 for $S$, Section 4 Proposition 4 for the exact effective bound on nondegenerate simple inputs, and Section 5 Theorem 7 for the density of $S$.
