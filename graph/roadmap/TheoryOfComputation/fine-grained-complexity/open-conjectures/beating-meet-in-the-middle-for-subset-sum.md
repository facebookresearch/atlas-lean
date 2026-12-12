# Beating the Meet-in-the-Middle Barrier for Subset Sum

It is open whether worst-case Subset Sum on $n$ integers can be solved in time $2^{(1/2-\varepsilon)n}$, up to factors polynomial in the input length, for a constant $\varepsilon > 0$; the $2^{n/2}$ meet-in-the-middle bound of Horowitz and Sahni from 1974 has been improved in the worst case only by polynomial factors.

An instance consists of positive integers $a_1, \dots, a_n$ and a target $t$, each written in binary with at most $b$ bits; the question is whether $\sum_{i \in S} a_i = t$ for some $S \subseteq \{1, \dots, n\}$. Write $O^*(T)$ for $T \cdot \mathrm{poly}(n, b)$.

**Question.** Is there a constant $\varepsilon > 0$ and an algorithm, deterministic or bounded-error randomized, deciding every instance in time $O^*(2^{(1/2-\varepsilon)n})$?

The bound must hold for all $b$, including $b$ much larger than $n$. Pseudo-polynomial algorithms running in time polynomial in $n$ and $t$ do not answer the question, because the hard instances have $t \ge 2^{\Omega(n)}$; average-case or random-instance algorithms do not answer it either.

## Depends on

- [The SUBSET-SUM problem](../../np-completeness/number-and-packing-problems/subset-sum/part-01/subset-sum-dec.md)

## Proof depends on

None.

## What would settle it

An algorithm meeting the bound on all instances settles it positively. A negative answer, unconditionally, implies $\mathsf{P} \ne \mathsf{NP}$; conditional lower bounds tying the $2^{n/2}$ barrier to a fine-grained hypothesis would be partial progress.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Horowitz and Sahni solve Subset Sum in time $O^*(2^{n/2})$ by sorting the subset sums of two halves; Schroeppel and Shamir keep time $O^*(2^{n/2})$ with space $O^*(2^{n/4})$. Chen, Jin, Randolph and Servedio give a worst-case algorithm with running time $O(2^{n/2} \cdot n^{-\gamma})$ for a constant $\gamma > 0.5023$ in the standard word-RAM model, the first improvement on meet-in-the-middle; it saves a polynomial factor and leaves the exponential base $2^{1/2}$ unchanged, so it does not answer the question. Woeginger poses the improvement of the exponent $n/2$ as an open problem in his surveys of exact algorithms.

## Sources

- E. Horowitz, S. Sahni, "Computing partitions with applications to the knapsack problem", *Journal of the ACM* 21(2) (1974) 277-292, [doi:10.1145/321812.321823](https://doi.org/10.1145/321812.321823).
- R. Schroeppel, A. Shamir, "A T = O(2^{n/2}), S = O(2^{n/4}) algorithm for certain NP-complete problems", *SIAM Journal on Computing* 10(3) (1981) 456-464, [doi:10.1137/0210033](https://doi.org/10.1137/0210033).
- X. Chen, Y. Jin, T. Randolph, R. A. Servedio, "Subset Sum in time 2^{n/2}/poly(n)", *APPROX/RANDOM 2023*, LIPIcs, [doi:10.4230/LIPIcs.APPROX/RANDOM.2023.39](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2023.39); arXiv:2301.07134v2.
- G. J. Woeginger, "Exact algorithms for NP-hard problems: a survey", LNCS 2570 (2003) 185-207, [doi:10.1007/3-540-36478-1_17](https://doi.org/10.1007/3-540-36478-1_17).
- G. J. Woeginger, "Open problems around exact algorithms", *Discrete Applied Mathematics* 156(3) (2008) 397-405, [doi:10.1016/j.dam.2007.03.023](https://doi.org/10.1016/j.dam.2007.03.023).
