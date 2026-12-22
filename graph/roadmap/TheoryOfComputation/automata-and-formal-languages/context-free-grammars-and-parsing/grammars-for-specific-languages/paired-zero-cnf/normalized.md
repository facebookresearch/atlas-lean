# The normalized grammar with separate local terminal wrappers

With indices $0,1,2$ for $S,A,B$, $3,4$ for the two binarization variables, and $5,6,7$ for
three separate zero-producing variables, start at $S$. Only $S$ can erase. Separate wrappers
are retained for the three old double-zero productions, even though they emit the same bit.
The alphabet remains binary and there is no production for the terminal one.

## Sources

- Anil Maheshwari and Michiel Smid, [*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf), 29 August 2024, §3.4.1, p. 111, final displayed grammar after Steps 4 and 5. We keep all eight nonterminals, rather than simplifying to a different grammar with the same language.
