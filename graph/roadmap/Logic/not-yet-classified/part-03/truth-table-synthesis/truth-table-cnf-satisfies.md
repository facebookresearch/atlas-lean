# Truth-table synthesis without auxiliary variables

For every Boolean function $f$ on
$n$ bits and every assignment $v$ of bits to the natural-numbered variables, the conjunction
built from the false rows is satisfied exactly when $f$ accepts the restriction of $v$ to
indices below $n$. No condition is imposed on $v$ at later indices.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The proof rejects each false input row by one clause and bounds the number of binary conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. Equivalence for a valuation on all natural indices restricted to its first $n$ coordinates is proved here.
