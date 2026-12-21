# Disjoint tests recover all off-diagonal rectangles

For a finite square real matrix, assume every rectangle on disjoint vertex sets is bounded by
$δ\sqrt{|S||T|}$ with $δ\ge0$, and assume $|B_{ii}|\le η$ for each diagonal entry with
$η\ge0$. Then all rectangles satisfy the bound with parameter $4δ+η$. Randomly splitting
vertices into two colors detects every ordered off-diagonal entry one quarter of the time;
the diagonal needs separate control. No graph structure or symmetry is assumed here.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, Theorem 4.16, p. 91, assumes disjointness for graphs. This finite all-matrix conversion is proved here with a separate diagonal hypothesis, not attributed to the book.
