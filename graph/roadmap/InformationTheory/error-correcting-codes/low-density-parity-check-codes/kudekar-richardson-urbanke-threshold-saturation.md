# Kudekar–Richardson–Urbanke threshold saturation via spatial coupling

Spatially coupling regular LDPC ensembles raises their belief-propagation threshold on the binary erasure channel to the maximum-a-posteriori threshold of the uncoupled ensemble.

**Theorem (Kudekar–Richardson–Urbanke, 2011).** For integers $3 \le \ell < r$, let $\varepsilon^{\mathrm{BP}}(\ell, r)$ and $\varepsilon^{\mathrm{MAP}}(\ell, r)$ be the belief-propagation and (bit-)maximum-a-posteriori thresholds on the binary erasure channel of the regular $(\ell, r)$ LDPC ensemble, defined in the limit of infinite block length: below the threshold the bit erasure probability of the respective decoder tends to $0$ as the block length tends to infinity. For the spatially coupled ensemble $(\ell, r, L, w)$ (a chain of $2L + 1$ positions with $M$ variable nodes per position, each variable node connected uniformly to check nodes in a window of $w$ positions, with termination at the chain ends), let $\varepsilon^{\mathrm{BP}}(\ell, r, L, w)$ be its belief-propagation threshold, defined by density evolution, i.e. in the limit $M \to \infty$ taken first with $L$ and $w$ fixed. Then

$$
\lim_{w \to \infty} \lim_{L \to \infty} \varepsilon^{\mathrm{BP}}(\ell, r, L, w) = \varepsilon^{\mathrm{MAP}}(\ell, r),
$$

while the design rate of the coupled ensemble, which for fixed $L$ and $w$ is below $1 - \ell/r$ because of the termination, tends to $1 - \ell/r$ as $L \to \infty$. The thresholds concern the bit erasure probability, not the block erasure probability. Since $\varepsilon^{\mathrm{MAP}}(\ell, r)$ tends to the Shannon limit $\ell/r$ as $\ell, r \to \infty$ with $\ell/r$ fixed, coupled ensembles approach the capacity of the erasure channel under belief propagation.

## Expansion

Write the coupled density evolution as a one-dimensional vector recursion over positions; the termination at the chain ends seeds decoding with perfectly known boundary bits. A potential-function (or area-theorem) argument shows that for $\varepsilon$ below the MAP threshold the only fixed point is the trivial one: a nontrivial fixed point would form a wave-like profile whose existence contradicts the negative potential gap. Upper bounds use the area theorem and the MAP threshold of the uncoupled ensemble.

Key unstated prerequisites needed before this node is ready for formalization:

- Density evolution for LDPC ensembles on the erasure channel and its BP threshold.
- The MAP threshold of regular LDPC ensembles via the area theorem and Maxwell construction.
- Fixed-point analysis of coupled vector recursions with boundary seeding.

## Depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Regular low-density parity-check matrix](is-regular.md)

## Proof depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Regular low-density parity-check matrix](is-regular.md)
- [Richardson–Urbanke concentration and density evolution for message passing](richardson-urbanke-density-evolution.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- S. Kudekar, T. J. Richardson and R. L. Urbanke, "Threshold saturation via spatial coupling: why convolutional LDPC ensembles perform so well over the BEC", *IEEE Transactions on Information Theory* 57(2) (2011), 803–834, [doi:10.1109/TIT.2010.2095072](https://doi.org/10.1109/TIT.2010.2095072) (main theorem).
