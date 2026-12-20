# Evaluation rule for the generated bit

For a field $K$, a seed-to-coefficient bijection, an embedding of the $n$ labels, and a chosen
subset $E$ of $K$, the bit at label $i$ is one exactly when $\sum_{j\lt t} c_j x_i^j\in E$, where
$x_i$ is its evaluation point and the $c_j$ are the coefficients decoded from the seed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for a short sampler, not a particular encoding of field elements. Here the bit is written explicitly as a subset-membership test on the polynomial with seed-specified coefficients.
