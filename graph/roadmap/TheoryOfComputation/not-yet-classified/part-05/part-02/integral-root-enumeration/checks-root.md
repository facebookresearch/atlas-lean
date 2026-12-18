# Executable check of a proposed integral root

For a polynomial code of arity $n$, check the length of a supplied list of signed coordinates
and test the polynomial for zero at that tuple. Each pair $(a,b)$ denotes the integer $a-b$;
noncanonical pairs representing the same integer are allowed. Wrong lengths are rejected.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §5.4.1, Theorem 5.4.3, pp. 175–176, tests successive integer tuples by polynomial evaluation. The signed-pair arithmetic and length check are defined here.
