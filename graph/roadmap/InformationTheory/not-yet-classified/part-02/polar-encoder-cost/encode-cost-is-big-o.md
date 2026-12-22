# Quasilinear encoder circuit cost

Along all dyadic blocklengths $n=2^t$, the number
of XOR gates plus selected readouts is $O(n\log_2 n)$ for arbitrary inputs and retained sets.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4.2, Proposition 16.4.5, p. 321. This version counts XOR gates and retained bit readouts; it does not bound the Lean evaluator’s runtime.
