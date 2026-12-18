# Agreement with Mathlib at integer alphabet sizes

For integer $q$ the real-parameter formula equals `Real.qaryEntropy` divided by the natural
logarithm of $q$; this converts the natural-log units to alphabet units. Its intended range
is $q\ge2$ and $p\in[0,1]$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §3.3, Definition 3.3.1, p. 61; the entropy uses logarithms to integer base q≥2; here division of Mathlib’s q-ary entropy in nats by ln q recovers that normalization.
