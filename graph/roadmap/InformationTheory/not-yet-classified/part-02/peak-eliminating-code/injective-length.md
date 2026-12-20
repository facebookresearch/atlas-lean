# Injectivity and length control on every binary input

For an explicit list $T$ of binary-word tickets, encoding is injective on all finite binary
words and increases the length of any word by at most one. Repeated tickets do not denote
distinct input words. The two endpoints of any heavy atom straddle the midpoint of its returned
cell strictly; thus even adjacent atoms with a common endpoint cannot share that cell.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The length and injectivity claims are proved here for the explicit table representation, including endpoint ties.
