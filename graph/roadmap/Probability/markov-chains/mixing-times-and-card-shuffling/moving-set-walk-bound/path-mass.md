# Weight of a path satisfying the moving masks

For a finite state space with decidable
equality, let $P_i$ be the real row transition kernels and $B_i$ the permitted sets. For a
path of $n$ steps starting at time $k$, keep the product of its $n$ transition entries if it
visits all $n+1$ prescribed sets, including the endpoints, and give it weight zero otherwise.
The uniform-start probability on a nonempty state space sums these weights and divides by $N$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17 p. 93 and Claim 4.20 p. 96 use one fixed set and kernel. This weighted event allows the sets and transition kernels to vary with time.
