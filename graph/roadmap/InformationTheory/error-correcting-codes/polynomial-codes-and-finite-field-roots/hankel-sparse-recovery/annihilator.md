# Monic prediction polynomial

For $2t$ field samples $s$, solve $Ha=-b$ with the
inverse of their Hankel matrix and $b_i=s_{i+t}$, and return $X^t+\sum_{j\lt t}a_jX^j$.
The recovery guarantee applies when the data have exactly $t$ distinct nodes of nonzero weight.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (locator recovery; monic prediction form here).
