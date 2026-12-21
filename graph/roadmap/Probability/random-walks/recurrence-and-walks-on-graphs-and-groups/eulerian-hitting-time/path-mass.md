# Weight of a finite trajectory from a fixed vertex

The argument lists the $t$ successive arrival vertices, excluding the known start. At each step
multiply by the number of forward darts to the chosen arrival divided by the current outdegree.
Positive outdegrees give a probability law even when outdegrees differ across vertices.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48, p. 35, uses a uniform outgoing-edge walk. This finite product represents its vertex trajectories, with parallel darts aggregated.
