# Visit probabilities by first-step conditioning

For the directed walk with positive outdegrees, the initial visit probability is one exactly
at the target. At the target it stays one at every horizon; elsewhere the next probability
is the average of the current probabilities weighted by outgoing dart multiplicities.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35, defines a visit event. The finite recurrence for that event is verified here against its trajectory weights.
