# Odd-power binary feature vector

Let $E$ be a field with a binary linear coordinate bijection $\phi:E\simeq\mathbb F_2^m$.
Given a natural $s$ and a field label $x$, concatenate the binary coordinates of
$x,x^3,\ldots,x^{2s-1}$ (the list is empty for $s=0$). The dot product of this vector with a
uniform $sm$-bit seed evaluates a uniform binary linear functional on the features.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter k-wise-independent bit sampler using the BCH redundancy bound; here x,x³,…,x^(2s−1) are expanded in an m-dimensional binary coordinate basis to define the features.
