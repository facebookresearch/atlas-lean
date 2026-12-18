# Richardson–Urbanke concentration and density evolution for message passing

The performance of message-passing decoding of random LDPC codes concentrates around its ensemble average, which converges to the cycle-free density-evolution value; this yields well-defined decoding thresholds.

**Theorem (Richardson–Urbanke, 2001).** Fix degree distributions $(\lambda, \rho)$ with finite maximal degrees, a binary-input memoryless output-symmetric channel $W$, and a symmetric message-passing decoder. For a code drawn from the LDPC ensemble of block length $n$ and a uniformly random codeword (equivalently, the all-zero codeword), let $Z_\ell$ be the fraction of incorrect variable-to-check messages after $\ell$ iterations. Then there are constants $\beta, \gamma > 0$ depending on $(\lambda, \rho)$, $\ell$ and the maximal degrees such that for every $\epsilon > 0$ and $n > 2\gamma/\epsilon$,

$$
P\bigl[|Z_\ell - p_\ell| > \epsilon\bigr] \le 2 e^{-\beta \epsilon^2 n},
$$

where $p_\ell$ is the error probability of the message after $\ell$ iterations on the cycle-free computation tree, computed by density evolution. Consequently there is a threshold $\sigma^*$ (for a channel family ordered by degradation) such that below it $p_\ell \to 0$, so the bit error rate can be made arbitrarily small for large $n$ and $\ell$, and above it $p_\ell$ stays bounded away from $0$.

## Expansion

Concentration around the expectation follows from the Azuma–Hoeffding inequality applied to an edge-exposure martingale on the random graph and the channel outputs, since each edge and each output affects $Z_\ell$ through a neighborhood of bounded size. The expectation converges to $p_\ell$ because the depth-$2\ell$ neighborhood of a random edge is a tree with probability $1 - O(1/n)$. Symmetry of the channel and decoder reduces the analysis to the all-zero codeword.

Key unstated prerequisites needed before this node is ready for formalization:

- LDPC ensembles defined by degree distributions and the configuration model.
- Azuma–Hoeffding inequality for martingales with bounded differences.
- Density evolution on tree-like neighborhoods and channel symmetry.

## Depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)

## Proof depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Regular low-density parity-check matrix](is-regular.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- T. J. Richardson and R. L. Urbanke, "The capacity of low-density parity-check codes under message-passing decoding", *IEEE Transactions on Information Theory* 47(2) (2001), 599–618, [doi:10.1109/18.910577](https://doi.org/10.1109/18.910577) (concentration theorem, convergence to the cycle-free case, and threshold).
