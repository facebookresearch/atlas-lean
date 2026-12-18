# Kudekar et al. Reed–Muller codes achieve capacity on erasure channels

Reed–Muller codes achieve capacity on the binary erasure channel under bit-MAP decoding; more generally, every sequence of binary linear codes with doubly transitive permutation groups does.

**Theorem (Kudekar et al., 2017).** Let $(C_n)$ be a sequence of binary linear codes of lengths $N_n \to \infty$ and rates $R_n \to R \in (0, 1)$ such that the permutation automorphism group of each $C_n$ is doubly transitive on the coordinate positions. For the binary erasure channel with erasure probability $\varepsilon < 1 - R$, the bit erasure probability of bit-MAP decoding (the probability that a fixed coordinate of a uniformly random codeword is not determined by the unerased coordinates) tends to $0$ as $n \to \infty$. In particular this holds for Reed–Muller codes $\mathrm{RM}(r_n, m_n)$ with $m_n \to \infty$ and rates converging to any $R \in (0, 1)$, whose automorphism group contains the affine group of $\mathbb{F}_2^{m_n}$.

## Expansion

For the binary erasure channel with erasure probability $\varepsilon$, let $h_i(\varepsilon)$ be the extrinsic erasure probability of coordinate $i$: the probability that bit $i$ is not determined by the other unerased coordinates. By double transitivity all $h_i$ are equal to a common EXIT function $h(\varepsilon)$, which is the probability that a monotone Boolean function of the erasure pattern of the other coordinates is true, symmetric under a transitive group; the bit-MAP erasure probability of a coordinate is $\varepsilon\, h(\varepsilon)$, since the bit must itself be erased and not recoverable from the others. The Friedgut–Kalai and Bourgain–Kalai sharp-threshold theorems give a sharp threshold for $h$, and the area theorem $\int_0^1 h(\varepsilon)\, d\varepsilon = R_n$ forces the threshold to be at $1 - R$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bit-MAP decoding on the erasure channel and the EXIT function.
- The area theorem relating the EXIT function to the code rate.
- Sharp-threshold theorems for monotone Boolean functions with transitive symmetry.

## Depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)

## Proof depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu and R. L. Urbanke, "Reed–Muller codes achieve capacity on erasure channels", *IEEE Transactions on Information Theory* 63(7) (2017), 4298–4316, [doi:10.1109/TIT.2017.2673829](https://doi.org/10.1109/TIT.2017.2673829) (main theorems).
