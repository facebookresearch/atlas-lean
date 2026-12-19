# Finite redundancy bound

Choose a cutoff fraction $q$ with $0\le p\lt q\le1/2$ for a nonempty iid Bernoulli-$p$ word.
At radius $\lfloor qn\rfloor$, the mean length divided by $n$ is at most
$H_2(q)+2/n+\exp(-2n(q-p)^2)$. The two additive bits before normalization cover the tag and
rounding the dictionary index width; the exponential term covers the escape branch.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, asks for an asymptotic mean-length target. The floor cutoff, two-bit overhead and exponential tail in this finite bound are proved here.
