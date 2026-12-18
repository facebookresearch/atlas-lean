# Clause excluding one input row

For a row of $n$ bits, take a disjunction of $n$
literals. Each literal uses its bit position as the variable and the opposite bit as polarity.
The resulting clause fails on that row and on no other row of width $n$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The proof rejects each false input row by one clause and bounds the number of binary conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The natural-indexed representation of the blocking clause, including the empty row, is defined here.
