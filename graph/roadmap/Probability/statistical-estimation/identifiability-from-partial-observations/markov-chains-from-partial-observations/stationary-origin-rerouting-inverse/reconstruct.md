# Stationary responses to one-origin rerouting determine the whole transition table

On a finite state space, use one stationary row per destination, including the baseline.
Assume a common nonzero transfer, positive observed origin masses and unit transition row
sums. Normalize each observed row by its origin entry. Subtract the normalized baseline and
divide by the transfer in every nonbaseline row. The inverse of this contrast matrix gives
the columns of the transition defect outside the origin; the row totals give the last column.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, random walks and stationary mass, pp. 35–37. Vadhan studies walks through transition matrices. The single-origin stationary-response inversion is proved here.
