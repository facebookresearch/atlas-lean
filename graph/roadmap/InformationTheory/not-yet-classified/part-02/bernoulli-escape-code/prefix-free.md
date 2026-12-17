# The tagged encoder is prefix-free

For each fixed $n,r$, no distinct $n$-bit inputs produce comparable codewords in prefix order.
Different branches have different first bits, and within each branch the payloads have equal
length. This remains true when the dictionary is a singleton or contains every word.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1), p. 130, requires exact decoding of each encoded block, not prefix-freeness. Prefix-freeness is an additional property proved for this tagged construction.
