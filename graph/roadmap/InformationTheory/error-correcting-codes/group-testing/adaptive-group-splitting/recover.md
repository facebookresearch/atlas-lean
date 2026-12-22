# Adaptive group splitting with a realized query trace

Given a population of size $N$, a positive block count $d$, and a Boolean pool oracle, scan $d$
blocks of width $2^h$ where $h=\lceil\log_2\lceil N/d\rceil\rceil$ for $N>0$, and $h=0$
for $N=0$. Ignore positions outside the population. Test each block once. After a positive test,
split the block into two halves if its width exceeds one. Return the detected set and the list of
queried pools in execution order. Correctness
requires the oracle to return the Boolean OR of the hidden membership bits in its pool.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429, give the asymptotic adaptive test count and ask for the upper-bound scheme. The padded blocks, recursive two-child splitting and explicit query trace are defined here.
