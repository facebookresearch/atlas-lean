# Local capacity tests for all cluster quotas in one audit

At a leaf the quota must fit in both stocks. At a fork, subtract the two child
quotas from its quota. The remainder must be nonnegative and fit in the sum of the
two opposite-direction capacities: in each direction take the smaller of the unused
first stock of one child and the unused second stock of the other. An unused stock
is truncated at zero. Every child must itself pass.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64. Vadhan considers events on pairs of outputs. The two-direction capacity tests are defined here.
