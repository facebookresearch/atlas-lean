# From syndrome compression to BSC decoding

Suppose a decompressor $D$ reconstructs the
Bernoulli noise $Z\in\mathbb F_2^n$ from the $k$-bit syndrome $ZH$, except with probability at
most $\tau$. Let $G$ and $R$ satisfy $GH=0$ and $GR=I$. Encode each $\max\{n-k,0\}$-bit message
$m$ as $mG$ and decode the received word $y$ as $(y-D(yH))R$. For every $m$, the probability that
this decoder returns a different message is at most $\tau$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.2, Proposition 16.2.1, p. 313. The source gives the per-message error bound for $m$ syndrome bits and message length $n-m$, using binary matrices with $GH=0$ and $GG^*=I$. The version proved here uses $k$ for the syndrome width and $\max\{n-k,0\}$ message bits, including the empty message when $k>n$; it asserts no running time.
