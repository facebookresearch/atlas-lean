# Partial Directed Coherence (PDC) and generalized PDC

Partial Directed Coherence (PDC) normalizes each entry of the MVAR frequency-domain autoregressive matrix $A(\omega)$ by its column norm, measuring the frequency-resolved direct linear influence from source channel $j$ to target channel $i$.

**Definition (Baccalá–Sameshima 2001).** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a stable causal $d$-channel $\mathrm{MVAR}(p)$ process ($d \ge 2$) with frequency-domain autoregressive matrix $A(\omega) = I_d - \sum_{k=1}^p A_k e^{-i\omega k}$ and innovation covariance $\Sigma = (\sigma_{ij}) \succ 0$. Because $\det A(\omega) \ne 0$ for every $\omega \in [-\pi, \pi]$, every column $a_j(\omega) = (A_{1j}(\omega), \dots, A_{dj}(\omega))^{\mathsf{T}}$ is strictly nonzero ($\|a_j(\omega)\|_2 > 0$). For channels $i, j \in \{1, \dots, d\}$ and frequency $\omega \in [-\pi, \pi]$, the **Partial Directed Coherence (PDC)** from channel $j$ to channel $i$ is

$$
\pi_{ij}(\omega) = \frac{A_{ij}(\omega)}{\sqrt{\sum_{k=1}^d |A_{kj}(\omega)|^2}}.
$$

To achieve invariance under diagonal channel rescaling, the **generalized PDC (gPDC)** (Baccalá–Sameshima–Takahashi 2007) weights each row by $\sigma_{kk}^{-1/2}$ ($\sigma_{kk} > 0$):

$$
\pi_{ij}^{\mathrm{g}}(\omega) = \frac{\sigma_{ii}^{-1/2}\,A_{ij}(\omega)}{\sqrt{\sum_{k=1}^d \sigma_{kk}^{-1}\,|A_{kj}(\omega)|^2}}.
$$

## Depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Proof depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Related topics

- [Information partial directed coherence and mutual information rate](../../../Biology/mathematical-neuroscience/synaptic-plasticity-learning-and-memory/learning-connectivity-and-behaviour/frequency-domain-connectivity-measures/information-partial-directed-coherence-and-mutual-information-rate.md)

## Sources

- L. A. Baccalá and K. Sameshima, "Partial directed coherence: a new concept in neural structure determination", *Biological Cybernetics* 84(6) (2001), 463–474, Section 2.3, Equations (18)–(20), [doi:10.1007/PL00007990](https://doi.org/10.1007/PL00007990).
- D. Y. Takahashi, L. A. Baccalá and K. Sameshima, "Information theoretic interpretation of frequency domain connectivity measures", *Biological Cybernetics* 103(6) (2010), 463–469, Section 2 (generalized and information PDC), [doi:10.1007/s00422-010-0410-x](https://doi.org/10.1007/s00422-010-0410-x).
- L. A. Baccalá, K. Sameshima and D. Y. Takahashi, "Generalized partial directed coherence", *Proceedings of the 15th International Conference on Digital Signal Processing (DSP)*, 2007, 163–166, [doi:10.1109/ICDSP.2007.4288544](https://doi.org/10.1109/ICDSP.2007.4288544).
