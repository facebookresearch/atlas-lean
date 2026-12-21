# Run the implicit-matrix evaluator, including directory generation

Given the input valuation and slot capacity, execute the bit machine for each flag and
incidence entry, retaining its answers in vectors. Evaluate these rows, then test whether any
marked output is true. The returned count includes constructing the unary queries, their local
transitions, storing the matrix, and evaluating it. It is not Lean runtime or a TM bit-time bound.

## Sources

- Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies circuits by querying their descriptions. The evaluator and its accounting for matrix construction are defined here.
