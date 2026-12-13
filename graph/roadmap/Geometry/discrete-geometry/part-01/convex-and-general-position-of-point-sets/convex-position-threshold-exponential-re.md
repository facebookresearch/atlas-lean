# Negation of Erdős Problem 651, as a statement to prove

For natural numbers $k$ and $n$ let $f_k(n)$ be the least $m$ such that every set of $m$ points of
$\mathbb{R}^k$ in general position (any at most $k + 1$ of them affinely independent) contains $n$
points in convex position (none of them in the convex hull of the others), with $f_k(n) = 0$ if
there is no such $m$. The statement that it is not the case that for every $k \ge 2$ there is a real
$c > 0$ with $(1 + c)^n < f_k(n)$ for all sufficiently large $n$.

Pohoata and Zakharov proved $f_d(n) = 2^{o(n)}$ for every $d \ge 3$.

The Erdős problem database (teorth/erdosproblems, `data/problems.yaml` at commit
`5b5a9d2e7a22f04d66590a1a666d89fa15043d7c`, entry 651) lists the status of Erdős Problem 651 as
"disproved (Lean)".

As of 7 December 2026, `convexPositionThresholdExponential_refuted` is proved in C. Pohoata and D.
Zakharov, Convex polytopes from fewer points, Duke Math. J. 174 (2025), no. 3, 449–471, Theorem 1.1
(read in arXiv:2208.04878v1); not proved here.

## Sources

- T. F. Bloom, Erdős Problems, Problem #651, https://www.erdosproblems.com/651; resolution: C. Pohoata and D. Zakharov, Convex polytopes from fewer points, arXiv:2208.04878 (2022), abstract: ES_d(n) = 2^{o(n)} for all d ≥ 3, ES_d(n) being the least number such that any ES_d(n) points in general position in ℝ^d contain n points in convex position; erdosproblems.com/651: the answer is no, even for k = 3, https://arxiv.org/abs/2208.04878.
- Erdős problem database, teorth/erdosproblems, `data/problems.yaml` at commit `5b5a9d2e7a22f04d66590a1a666d89fa15043d7c`, entry 651 (status "disproved (Lean)"), https://github.com/teorth/erdosproblems/blob/5b5a9d2e7a22f04d66590a1a666d89fa15043d7c/data/problems.yaml.
