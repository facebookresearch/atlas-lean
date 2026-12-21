# Strong failure probability for all capped laws simultaneously

For positive $D,M$ and $1\le K\le N$, the probability that a random full table fails at
error $e\ge0$ for even one source of atom cap $1/K$ is at most
$\min(1,\binom NK 2^{DM}\exp(-2KDe^2))$. The event count is over the joint seed-output
alphabet; the source count uses only $K$-element subsets, by the top-support inequality.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, Theorem 6.17, p. 179; The source states existence; here the finite union over K-supports and joint events gives min(1, binom(N,K)·2^(DM)·exp(−2KDe²)).
