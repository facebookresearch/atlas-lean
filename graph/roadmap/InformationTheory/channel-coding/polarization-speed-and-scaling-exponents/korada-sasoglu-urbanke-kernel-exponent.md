# Korada–Şaşoğlu–Urbanke exponent of polar kernels

Polar codes built from an l-by-l binary kernel polarize every channel of intermediate capacity exactly when the kernel is not upper triangular up to column permutation, and at positive rates their successive-cancellation block error decays like 2 to the minus N to the beta for every beta below the partial-distance exponent.

**Theorem (Korada–Şaşoğlu–Urbanke, 2010).** Let $G$ be an invertible $\ell \times \ell$ matrix over $\mathbb{F}_2$, $\ell \ge 2$, and consider the synthetic channels of the transform $G^{\otimes n}$, $N = \ell^n$, and successive-cancellation decoding, on binary-input memoryless output-symmetric (BMS) channels $W$. Then:

1. For every BMS channel $W$ with $0 < I(W) < 1$, the synthetic channels polarize (the fraction of them with symmetric capacity in $(\delta, 1 - \delta)$ tends to $0$ for every $\delta > 0$) if and only if no column permutation of $G$ is upper triangular. (For $I(W) \in \{0, 1\}$ all synthetic channels are already extremal.)
2. For such $G$ define the partial distances $D_i = d_H(g_i, \langle g_{i+1}, \ldots, g_\ell\rangle)$, where $g_i$ is the $i$-th row and $\langle g_{\ell+1}, \ldots \rangle = \{0\}$, and the exponent $E(G) = \frac1\ell \sum_{i=1}^{\ell} \log_\ell D_i$. For every BMS channel $W$ with $0 < I(W) < 1$ and every fixed rate $0 < R < I(W)$: if $\beta < E(G)$, then for all large $n$ there are information sets of size at least $NR$ whose successive-cancellation block error probability is at most $2^{-N^{\beta}}$; if $\beta > E(G)$, then for all large $n$ every information set of size at least $NR$ has successive-cancellation block error probability at least $2^{-N^{\beta}}$.
3. $E(G) \le \tfrac12$ for all $\ell \le 15$, there is a $16 \times 16$ kernel with $E(G) > \tfrac12$, and $\sup_G E(G) \to 1$ as $\ell \to \infty$.

## Expansion

Polarization reduces to the martingale behaviour of the synthetic channels' Bhattacharyya parameters, which converge to $0$ or $1$ almost surely along the random recursion when the kernel mixes nontrivially; an upper triangular kernel (after permutation) leaves the parameters unchanged. The exponent comes from the probabilistic polarization-speed theorem: along the recursion, kernel position $i$ raises the Bhattacharyya parameter roughly to the power $D_i$, and a law-of-large-numbers analysis of the random product of these powers shows that $Z \le 2^{-N^{\beta}}$ for a fraction of synthetic channels tending to $I(W)$ when $\beta < E(G)$, and for a vanishing fraction when $\beta > E(G)$. These translate into the block-error bounds through the union bound over the information set and the fact that the block error is at least the largest synthetic error; positive rate is needed for the lower bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Polar transforms with general kernels and successive-cancellation decoding.
- Bhattacharyya parameter recursion and martingale convergence.
- Large deviations for random products along a branching recursion.

## Depends on

- [Arikan's channel polarization theorem](arikan-channel-polarization.md)
- [Arikan-Telatar: rate of polarization](rate-of-channel-polarization.md)

## Proof depends on

- [Arikan's channel polarization theorem](arikan-channel-polarization.md)
- [Arikan-Telatar: rate of polarization](rate-of-channel-polarization.md)
- [Polar codes and successive cancellation decoding](polar-codes-and-successive-cancellation-decoding.md)
- [Polar codes achieve the capacity of BMS channels](polar-codes-achieve-symmetric-capacity.md)

## Sources

- S. B. Korada, E. Şaşoğlu and R. Urbanke, "Polar codes: characterization of exponent, bounds, and constructions", *IEEE Transactions on Information Theory* 56(12) (2010), 6253–6264, [doi:10.1109/TIT.2010.2080990](https://doi.org/10.1109/TIT.2010.2080990) (main theorems).
