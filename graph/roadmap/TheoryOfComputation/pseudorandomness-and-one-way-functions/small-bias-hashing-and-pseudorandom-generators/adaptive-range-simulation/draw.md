# One block, one attempted request

Take the second index in a complete copy of a range
of size $m$; time out on the residual $2^w\bmod m$ indices. Not even a biased value is emitted
on a timeout. Trees always request a nonempty range.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, asks for robustness to range sampling. The complete-copy indexing and finite timeout rule are one implementation here.
