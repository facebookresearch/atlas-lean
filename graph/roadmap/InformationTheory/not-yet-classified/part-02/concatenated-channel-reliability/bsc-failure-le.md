# Concatenation on the binary symmetric channel

The outer encoder sends a message to $N$
symbols; the inner encoder maps each symbol to an $m$-bit block. All $Nm$ bits flip independently
with probability $p \in [0,1]$. Suppose each sent symbol is recovered by the inner decoder with
error probability at most $\gamma/2$, where $\gamma \ge 0$. Suppose the outer decoder corrects
all words at Hamming distance at most $\gamma N$ from each encoding. Then, for every message,
inner decisions followed by outer decoding fail with probability at most $\exp(-\gamma N/6)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §15.1, Algorithm 15.1.1, p. 305; §15.2, p. 306; §15.4, Theorem 15.4.1(c), p. 308: the finite exp(−γN/6) reliability step for independent BSC bits is proved under given constituent-decoder guarantees. The near-capacity code existence, asymptotic instantiation and polynomial decoding time are not claimed.
