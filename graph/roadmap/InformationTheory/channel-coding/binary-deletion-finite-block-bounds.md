# From finite blocks to capacity under binary deletions

Fix a deletion probability $0\le d<1$. Let $C(d)$ be operational capacity with vanishing
maximal error and $C_n(d)$ the maximum mutual information for a length-$n$ input divided
by $n$, both in bits per transmitted bit. Then

$$
C(d)=\lim_{n\to\infty} C_n(d)=\inf_{n\ge 1} C_n(d).
$$

For every positive integer $n$ the two-sided estimate is

$$
C_n(d)-\frac{\log_2(n+1)}{n}\le C(d)\le C_n(d).
$$

The restriction $d<1$ keeps the expected number of output symbols per input symbol
strictly positive, as required in the synchronization-channel coding theorem cited below.

## Depends on

- [Operational capacity of the binary deletion channel](binary-deletion-operational-capacity.md)
- [Finite-block mutual information for binary deletions](binary-deletion-block-information.md)

## Proof depends on

The coding theorem for synchronization channels with positive bounded mean output length,
subadditivity of the unnormalized information maxima, and the finite-block estimate for the
loss of synchronization at block boundaries.

## Expansion

Separate the coding theorem identifying the operational rate with the information limit
from the argument for the infimum. For the latter, separate the comparison with a channel
that reveals a block boundary from the application of Fekete's lemma. Treat the lower
estimate with its explicit finite-length correction separately from the infimum argument.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1.1, p. 2 (binary deletion law); §2, Definition 1, p. 5, Theorem 3, equations (3)–(4), Lemma 4, equation (6) and Theorem 5, p. 6, and the boundary-marker argument and equation (7), pp. 6–7.
