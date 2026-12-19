# A uniform message that is easy to guess despite a concentrated observation

On a
finite message alphabet of size $M>0$, let the observation report the true symbol with
probability $1-r$ and a fixed default symbol otherwise, for $0\le r\le1$. The largest
observation atom is $r+(1-r)/M$. Reporting the observation itself achieves the optimal
guess probability $1-r+r/M$, with ties permitted in the default row.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.7(5), p. 206, asks for a separation on bit strings. The construction on an arbitrary alphabet and its exact probabilities are proved here.
