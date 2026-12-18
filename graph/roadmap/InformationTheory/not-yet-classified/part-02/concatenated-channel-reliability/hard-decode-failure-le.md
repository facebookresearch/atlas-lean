# Reliability under independent block channels

The outer encoder maps messages in $M$ to
words of $N$ symbols in $A$. For each position $i$ and sent symbol $a$, the nonnegative weights
$W_i(a,y)$ sum to one over the finite set $Y$ of received blocks. Conditional on the message,
these blocks are independent. Assume that the inner decoder $Y \to A$ has error probability
at most $\gamma/2$ for every $i,a$, with $\gamma \ge 0$. Assume the outer decoder returns the
sent message whenever the number of wrong symbol estimates is at most $\gamma N$. Then for
each message the probability of a wrong final decision is at most $\exp(-\gamma N/6)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §15.2, p. 306: for the BSC construction, per-block error ≤γ/2 and correction of ≤γN symbol errors give failure ≤exp(−γN/6). Here this per-message estimate holds for independent, possibly nonidentical finite block channels; it bounds failure rather than making the two bad events identical.
