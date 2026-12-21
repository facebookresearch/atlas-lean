# Mean scan length when a query marks a set of targets

A scan of length
$n$ pays for step $k+1$ precisely when its first $k$ inspected labels all avoid the targets.
Here the query supplies the complement of the target set. The proper prefix sets are
recorded without their internal order, and an empty target costs all $n$ inspections.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling, p. 24; §2.3.3, first-witness ordering, pp. 29–30. Vadhan uses sampling and ordered first witnesses. The target-dependent cost of the random scan is defined here.
