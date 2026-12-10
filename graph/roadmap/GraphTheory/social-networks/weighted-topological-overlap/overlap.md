# Overlap

For a finite real matrix `A`, the overlap is one on the diagonal. For `i ≠ j` it is
`((A * A) i j + A i j) / (min (connectivity A i) (connectivity A j) + 1 - A i j)`.
For symmetric loopless weights in `[0,1]` this denominator is at least one; outside these
hypotheses the formula still uses real division, so a zero denominator gives zero.
