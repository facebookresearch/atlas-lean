# Directed Transfer Function (DTF)

The Directed Transfer Function (DTF) normalizes each entry of the MVAR transfer matrix $H(\omega) = A(\omega)^{-1}$ by its row norm, quantifying the fraction of target-channel inflow at frequency $\omega$ arriving from source channel $j$ via all direct and indirect pathways.

**Definition (Kamiński–Blinowska 1991).** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a stable causal $d$-channel $\mathrm{MVAR}(p)$ process ($d \ge 2$) with transfer matrix $H(\omega) = A(\omega)^{-1}$ on $[-\pi, \pi]$. Because $\det H(\omega) = (\det A(\omega))^{-1} \ne 0$ for every $\omega \in [-\pi, \pi]$, every row $(H_{i1}(\omega), \dots, H_{id}(\omega))$ has strictly positive Euclidean norm. For channels $i, j \in \{1, \dots, d\}$ and frequency $\omega \in [-\pi, \pi]$, the **Directed Transfer Function (DTF)** from source channel $j$ to target channel $i$ is

$$
\gamma_{ij}(\omega) = \frac{H_{ij}(\omega)}{\sqrt{\sum_{k=1}^d |H_{ik}(\omega)|^2}},
$$

with squared normalized magnitude $|\gamma_{ij}(\omega)|^2 \in [0, 1]$.

## Depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Proof depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Related topics

- [Information partial directed coherence and mutual information rate](../../../Biology/mathematical-neuroscience/synaptic-plasticity-learning-and-memory/learning-connectivity-and-behaviour/frequency-domain-connectivity-measures/information-partial-directed-coherence-and-mutual-information-rate.md)

## Sources

- M. J. Kamiński and K. J. Blinowska, "A new method of the description of the information flow in the brain structures", *Biological Cybernetics* 65(3) (1991), 203–210, [doi:10.1007/BF00198091](https://doi.org/10.1007/BF00198091).
- M. Kamiński, M. Ding, W. A. Truccolo and S. L. Bressler, "Evaluating causal relations in neural systems: Granger causality, directed transfer function and statistical assessment of significance", *Biological Cybernetics* 85(2) (2001), 145–157, [doi:10.1007/s004220000235](https://doi.org/10.1007/s004220000235).
