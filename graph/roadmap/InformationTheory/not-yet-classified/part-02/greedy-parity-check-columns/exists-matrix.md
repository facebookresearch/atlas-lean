# Existence without a prescribed search order

Take a finite field of $q$ elements with decidable equality and integers $n>0$ and $d\ge2$.
Suppose the ball of radius $\max\{d-2,0\}$ in length $\max\{n-1,0\}$ has size below $q^h$.
Then an $h$-row check matrix on $n$ coordinates defines a code of dimension at least
$\max\{n-h,0\}$ in which distinct words differ on at least $d$ coordinates.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for an algorithm with a time bound. The finite matrix existence implication under the strict ball-size condition is proved here without a complexity analysis.
