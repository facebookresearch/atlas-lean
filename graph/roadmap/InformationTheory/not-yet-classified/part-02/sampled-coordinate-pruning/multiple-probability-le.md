# Probability of multiple affine candidates

For a translate $a+V$ of a linear word space of dimension at most $s$ over a field with
finite-dimensional coordinate symbols, suppose distinct words of $V$ have distance at least $d\le
N$, with $N>0$ and $0\le s\le t$. Against any received word $y$, the probability that two distinct
candidates match all $t$ uniform independent coordinates is at most $\binom{t}{k}(1-d/N)^k$, with
$k=\max\{t-s,0\}+1$ and exact natural subtraction. Empty fibers are not bad events.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, asks for a positive-dimension probability. Here multiple candidates in a translate imply a surviving direction, giving the same bound with k=t−s+1 for s≤t; empty fibers are not counted.
