# Whole-directory rounding by integer arithmetic

Take a list of address triples and numerator trees of height at most three, with a supplied
common denominator $d+1$. At precision $b$ the circuit directory is obtained by retaining the
addresses and applying integer rounding to each row. From any initial register the error on any
$[0,1]$ payoff is at most $3T/2^b$ for $T$ instructions. This is a uniform transformation of
given finite data, not a uniformity result for families of arbitrary real matrices.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source states uniform polynomial-time simulability. The $3T/2^b$ error estimate for the specified integer-built rational directory is proved here.
