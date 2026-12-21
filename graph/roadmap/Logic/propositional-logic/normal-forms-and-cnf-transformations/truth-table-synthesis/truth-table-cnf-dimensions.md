# The number and widths of truth-table clauses

For a Boolean function of $n$ inputs,
let $t$ be the number of input rows where its value is false. Its false-row conjunction has
exactly $t$ clauses, all of width $n$, and $t\le 2^n$. Width counts literal occurrences.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The proof rejects each false input row by one clause and bounds the number of binary conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The exact false-row-dependent count and uniform list widths, including zero inputs, are proved here rather than quoted as separate bounds.
