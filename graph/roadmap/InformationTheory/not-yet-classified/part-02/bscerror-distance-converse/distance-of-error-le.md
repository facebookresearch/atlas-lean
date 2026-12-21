# Distance forced by exponential reliability

Fix $0\lt p<1/2$ and real $\gamma$. Suppose every
message in a length-$n$ binary encoder has error probability at most $2^{-\gamma n}$ under a
fixed deterministic decoder for the BSC with crossover $p$. Then every distinct pair of messages
has encoded distance at least $(\gamma n-1)/\log_2(1/(2p))$. The numerator is a real difference;
it can be negative at short lengths. No injectivity or finiteness of the message type is assumed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.5, p. 129. The exercise asks for some positive relative distance; it gives no finite constant. Here the explicit bound (γn−1)/log₂(1/(2p)) is derived for 0<p<1/2.
