# Word error bound on true-prefix entropies

Let $W$ be the transformed bit word of a source
draw. The probability of incorrect decompression is at most $\sum_{i\notin S} H(W_i\mid W_{\lt i})$,
hence, for $\tau \ge 0$, at most $n\tau$ if each omitted coordinate has conditional entropy at most $\tau$ bits. The
transform can be any bijection: Bernoulli product sources and invertible binary matrices are
special cases.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.3.2, Lemma 16.3.3, p. 317, for the $n\tau$ bound with transformed Bernoulli product bits. The entropy-sum form here covers an arbitrary source law and bijective binary transform.
