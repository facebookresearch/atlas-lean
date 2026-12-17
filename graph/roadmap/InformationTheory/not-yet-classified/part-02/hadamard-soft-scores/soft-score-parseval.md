# Exact Hadamard score energy and its nonnegative counterpart

Take any binary received table $r$ on the $2^t$ positions of the homogeneous Hadamard code of
order $t\ge0$. For every binary message $a$ let $c_a$ be one half minus the relative Hamming
distance from $r$ to the encoding of $a$. Then $\sum_a c_a^2=1/4$. Replacing each score by
its positive part $\max(0,c_a)$ gives nonnegative weights of total squared weight at most $1/4$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.4(1), p. 299. The exercise asks to bound the sum of squared signed scores by one. For the homogeneous binary Hadamard family the sum is proved to equal 1/4, with at most that energy after clipping negative scores.
