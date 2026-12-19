# A conjunctive formula for a truth table

Let $f$ assign an output bit to each row
of $n$ bits. Form a conjunction with one clause for each row where $f$ is false. In that
clause use each of the $n$ input variables once, with the polarity opposite to its bit in the
row. Empty disjunctions mean false and empty conjunctions mean true, also for $n=0$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §2.2, Claim 2.14 and its proof, p. 46, <https://theory.cs.princeton.edu/complexity/book.pdf>. The proof rejects each false input row by one clause and bounds the number of binary conjunction and disjunction symbols by $\ell 2^\ell$ for $\ell$ input bits. The list representation and both empty Boolean constants, including the nullary case, are specified here.
