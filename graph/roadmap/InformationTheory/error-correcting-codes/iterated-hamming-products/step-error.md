# Squaring the decoder error at a product step

For an outer constituent $H$ of length $n$ correcting one bit and an inner row channel $P$
with failure probability at most $\delta$ uniformly over all row messages, the product
response has error probability at most $\binom n2\delta^2$ on every transmitted array.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. Its hint asks for δ_i≤4^i δ_(i−1)^2. Here the sharper binomial(n,2) coefficient is proved for arbitrary independent row channels satisfying a common error bound.
