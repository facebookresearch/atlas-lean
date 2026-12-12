# Abbe–Sandon Reed–Muller codes achieve capacity on symmetric channels

Reed–Muller codes achieve Shannon capacity on every binary memoryless symmetric channel: at any rate below capacity, their block error probability under maximum-likelihood decoding tends to zero.

**Theorem (Abbe–Sandon, 2023).** Let $W$ be a binary-input memoryless output-symmetric channel with capacity $C(W) \in (0, 1)$, and let $\mathrm{RM}(r_m, m)$ be Reed–Muller codes of length $2^m$ whose rates converge to $R < C(W)$ as $m \to \infty$. Then the block error probability of maximum-likelihood decoding of $\mathrm{RM}(r_m, m)$ over $W$ tends to $0$ as $m \to \infty$.

## Expansion

Write a codeword of $\mathrm{RM}(r, m)$ via subcodes on subspaces and analyze decoding of the codeword restricted to random subspaces of dimension decreasing step by step. A key ingredient is that bit-error probability below capacity vanishes (proved for these codes using symmetry and information-theoretic sharp-threshold arguments), and the main new step boosts vanishing bit error to vanishing block error by exploiting the recursive (Plotkin) structure and a careful entropy accounting over nested subcodes. For the binary erasure channel, capacity achievement under bit-MAP decoding was established earlier for doubly transitive codes (a separate page); the new content here is vanishing block error on every binary memoryless symmetric channel.

Key unstated prerequisites needed before this node is ready for formalization:

- Reed–Muller codes, their Plotkin recursive structure and affine-invariance.
- Binary memoryless symmetric channels, conditional entropy of codewords given outputs and the relation to bit-MAP error.
- Vanishing bit error probability below capacity for Reed–Muller codes.

## Depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)
- [Shannon's channel coding theorem, achievability](../../channel-coding/shannon-s-channel-coding-theorem/channel-coding-achievability.md)

## Proof depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)
- [Shannon's channel coding theorem, achievability](../../channel-coding/shannon-s-channel-coding-theorem/channel-coding-achievability.md)
- [Kudekar et al. Reed–Muller codes achieve capacity on erasure channels](kudekar-reed-muller-capacity-erasure.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)

## Sources

- E. Abbe and C. Sandon, "A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels", *Proceedings of the 64th IEEE Symposium on Foundations of Computer Science (FOCS)* (2023), 177–193, [doi:10.1109/FOCS57990.2023.00020](https://doi.org/10.1109/FOCS57990.2023.00020) (main theorem).
