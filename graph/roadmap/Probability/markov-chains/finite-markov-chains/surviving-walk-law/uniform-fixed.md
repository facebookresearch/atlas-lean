# Fixed-mask uniform-start survival in row-vector form

Let $M$ be a nonnegative matrix on a finite state space, $u$ the constant row vector with
entries $1/|V|$, and $P$ the diagonal indicator of a fixed allowed set. The backward normalizer
for $n$ transitions is the sum of the entries of $uP(MP)^n$. For a nonempty state space and a
stochastic matrix this is the probability that all $n+1$ visits lie in the set; the algebraic
identity itself holds for arbitrary nonnegative weights.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96: the source uses $t$ visited vertices of a regular walk and $t-1$ transitions. Here the backward normalizer recovers that row sum with $n=t-1$, without invoking Claim 4.21's operator bound.
