# A single fair-bit bank samples dyadic output intervals exactly

In a column with integer output counts summing to $2^b$, take consecutive cumulative counts
$L\le H\le2^b$. On the same $b$ fair bits, compare against both thresholds. The event of passing
only the larger threshold has mass $(H-L)/2^b$, with subtraction in the reals.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text samples a dyadic column using equiprobable tickets. The exact interval identity for these two monotone Boolean threshold comparators is proved here.
