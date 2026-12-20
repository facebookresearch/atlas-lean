# First-level Fourier bound for bit-query algorithms

Evaluate a finite binary decision
tree on independent uniform sign bits, assigning a real value to each of the two possible
output symbols. For each coordinate, its first-level coefficient is the mean of its sign
times the computed value. The square of their sum is at most the mean squared output times
the expected number of distinct coordinates queried. Repeated tests are allowed and are
counted once on each input path.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The OS inequality, p. 232 (proof pp. 234–235), bounds the sum of singleton coefficients by the quadratic norm times the square root of optimal expected query cost. The squared uniform-input estimate for a supplied tree, counting distinct positions even on repeated-query paths, is proved here.
