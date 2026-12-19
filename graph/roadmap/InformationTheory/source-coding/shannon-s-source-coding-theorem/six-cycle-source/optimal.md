# Optimal expected length among binary prefix codes

Fix a start $v$ and a horizon $t$. Any binary code that is prefix-free on the supported
color words has expected bit length at least their entropy. Together with `expected_length`
and `prefix_free`, this is a finite-block optimum, not a general source-coding theorem.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal compression rate. Here the dyadic path masses also give optimality among binary prefix codes at each fixed horizon and start, not just in the limit.
