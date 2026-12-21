# A counted Walsh butterfly transform

On a table of $2^n$ integer entries indexed by binary words, recursively transform the two
halves indexed by the first bit. At every pair of transformed entries write both their sum
and their difference. Return the complete table and a count charging one addition and one
subtraction per pair, counting each half transform only once. The zero-bit case copies the
sole entry and performs no arithmetic.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 1.12, pp. 36–37, defines the recursive Walsh matrices and asks for fast multiplication. The integer transform together with its explicit operation counter is defined here.
