# Cost of an actual path

Successful entries in the trace count the simulated range
requests. One further request used a block exactly when the simulation timed out. The number
of consumed blocks is bounded by the original query budget and their bit length by $dw$.
A shorter path does not have to use the padding at the end of the supplied tape.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, asks about a random-bit machine simulation. Here the bound counts range queries and bits, not time for computing the range or the next node.
