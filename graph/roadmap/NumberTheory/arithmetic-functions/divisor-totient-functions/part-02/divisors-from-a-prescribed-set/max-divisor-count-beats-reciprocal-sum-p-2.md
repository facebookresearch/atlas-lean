# Divisor counts from a set outgrow every power of its reciprocal sum

For every infinite set $A$ of natural numbers, every natural number $k$ and every real $M$, there
are infinitely many natural numbers $x$ with

$$\max_{1 \le n < x} d_A(n) > M \Bigl(\sum_{n \in A,\ 1 \le n < x} \frac1n\Bigr)^k,$$

where $d_A(n)$ is the number of elements of $A$ dividing $n$ (the maximum is $0$ when $x \le 1$).
That is, the quotient has limit superior $\infty$.

It asserts the proposition [Erdős Problem 444 (divisors from a set versus its reciprocal
sum)](max-divisor-count-beats-reciprocal-sum-p.md).

## Sources

- T. F. Bloom, Erdős Problems, Problem #444, https://www.erdosproblems.com/444 (page read 11 December 2026, in a stored copy of 28 November 2026; records: "The answer is yes, proved by Erdős and Sárkőzy [ErSa80].").
- P. Erdős and A. Sárközy, Some asymptotic formulas on generalized divisor functions. IV, Studia Sci. Math. Hungar. (1980), 467–479.
