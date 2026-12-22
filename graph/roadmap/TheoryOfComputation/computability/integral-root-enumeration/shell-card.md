# Number of lattice points inspected in a positive-radius shell

For $n$ integer coordinates and radius $d+1$, take the box $[-(d+1),d+1]^n$ and remove the
box $[-d,d]^n$. Its cardinality is $(2d+3)^n-(2d+1)^n$, with natural subtraction truncated
at zero. When $n=0$ the difference is empty at every positive radius.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §5.4.1, p. 175, displays the shell count in the proof of Theorem 5.4.3. Here the positive radius is written $d+1$, and the empty-dimensional case is included.
