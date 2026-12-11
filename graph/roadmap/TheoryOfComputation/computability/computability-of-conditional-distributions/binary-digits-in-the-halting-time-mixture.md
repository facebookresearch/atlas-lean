# Binary digits in the halting-time mixture

Two finite-digit calculations underlie the construction. For computability, the first $k$ steps of $M_N$ determine which input supplies digit $k$ of the observation: $V$ before the halting step, the biased bit $C$ at that step, and digits of $U$ afterwards. The binary expansions of $U$ and $V$ are taken on their full-measure set of nondyadic values.

For the component laws, the integer part of $2^{j+1}X_j$ is almost surely $2\lfloor2^jV\rfloor+C$, and the fractional part is $U$.

## Expansion

Separate the bounded simulation and binary-name calculation in Proposition 7.1 from the uniform cell and parity calculation in Lemma 7.2.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Almost computable random variables](almost-computable-random-variables.md)
- [Dyadic rationals](../../../Probability/stochastic-calculus/kolmogorov-continuity-theorem/dyadic-rationals.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §7, proofs of Proposition 7.1 and Lemma 7.2.
