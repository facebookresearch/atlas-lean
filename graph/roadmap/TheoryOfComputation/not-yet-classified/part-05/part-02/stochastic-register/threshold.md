# Dyadic threshold comparison on a bit bank

For a width $b$ and a natural cutoff $K$, return a Boolean using the most significant bit
first. A low-order half cutoff uses conjunction with that bit; a larger cutoff uses
disjunction and passes the excess over $2^{b-1}$ to the remaining bits. At width zero return
whether $K>0$. The recurrence for a positive width uses the half-bank size in ordinary integer
arithmetic.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses equiprobable tickets and cumulative counts. This Boolean comparator and its bit-order convention are defined here.
