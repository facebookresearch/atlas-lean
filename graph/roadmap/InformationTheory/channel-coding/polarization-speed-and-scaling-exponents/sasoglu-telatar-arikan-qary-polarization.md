# Şaşoğlu–Telatar–Arıkan polarization for arbitrary discrete memoryless channels

Channel polarization extends to every discrete memoryless channel with a q-ary input alphabet: for prime q the modular Arıkan transform polarizes, and for general q suitable randomized or composite transforms do, giving codes achieving the symmetric capacity.

**Theorem (Şaşoğlu–Telatar–Arıkan, 2009).** Let $W$ be a discrete memoryless channel with input alphabet $\{0, 1, \ldots, q - 1\}$, $q \ge 2$, and symmetric capacity $I(W)$ (mutual information with uniform inputs). If $q$ is prime, the transform $(u_1, u_2) \mapsto (u_1 + u_2 \bmod q,\ u_2)$ applied recursively polarizes $W$: as $n \to \infty$, the fraction of the $2^n$ synthetic channels with symmetric capacity in $(\delta, \log_2 q - \delta)$ tends to $0$ for every $\delta > 0$, the fraction that are nearly noiseless tends to $I(W)/\log_2 q$, and polar codes with successive-cancellation decoding achieve every rate below $I(W)$ with block error probability $O(2^{-N^{\beta}})$ for every $\beta < \tfrac12$. For arbitrary $q$, polarization and the same coding result hold when the transform uses randomly chosen permutations of the input alphabet at each step.

## Expansion

As in the binary case, define a Bhattacharyya-type parameter for $q$-ary channels that upper bounds the error probability, and show that under the transform it evolves as a bounded martingale-like process. The key extremal fact for prime $q$ is that $u_1 + u_2$ mixes inputs enough that the process cannot converge to an intermediate value; for composite $q$ the subgroup structure can create intermediate fixed points, which random permutations destroy. The rate-of-polarization argument then yields the $2^{-N^{\beta}}$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Symmetric capacity and Bhattacharyya parameters for $q$-ary input channels.
- Martingale convergence for the polarization process.
- Additive subgroups of $\mathbb{Z}_q$ and their role in non-polarizing fixed points.

## Depends on

- [Arikan's channel polarization theorem](arikan-channel-polarization.md)

## Proof depends on

- [Arikan's channel polarization theorem](arikan-channel-polarization.md)
- [Arikan-Telatar: rate of polarization](rate-of-channel-polarization.md)
- [Polar codes achieve the capacity of BMS channels](polar-codes-achieve-symmetric-capacity.md)

## Sources

- E. Şaşoğlu, E. Telatar and E. Arıkan, "Polarization for arbitrary discrete memoryless channels", *Proceedings of the IEEE Information Theory Workshop* (2009), 144–148, [doi:10.1109/ITW.2009.5351487](https://doi.org/10.1109/ITW.2009.5351487) (main theorems).
