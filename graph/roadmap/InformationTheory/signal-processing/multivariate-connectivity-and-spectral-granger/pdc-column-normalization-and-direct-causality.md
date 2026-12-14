# Column normalization and direct Granger-causality characterization of PDC

Squared PDC values sum to one across all targets outgoing from any source channel, and off-diagonal PDC vanishes identically across frequency if and only if all direct lag-$k$ MVAR coefficients from source $j$ to target $i$ are zero.

**Theorem (Baccalá–Sameshima 2001).** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a stable causal $d$-channel $\mathrm{MVAR}(p)$ process ($d \ge 2$) with Partial Directed Coherence $\pi_{ij}(\omega)$ (or generalized PDC $\pi_{ij}^{\mathrm{g}}(\omega)$). Then:

1. **Column normalization (outflow partition):** For every source channel $j \in \{1, \dots, d\}$ and every frequency $\omega \in [-\pi, \pi]$,

$$
0 \le |\pi_{ij}(\omega)|^2 \le 1, \qquad \sum_{i=1}^d |\pi_{ij}(\omega)|^2 = 1,
$$

and identically $\sum_{i=1}^d |\pi_{ij}^{\mathrm{g}}(\omega)|^2 = 1$.

2. **Exact direct Granger non-causality equivalence:** For distinct channels $i \ne j$, the following are equivalent:
   - $\pi_{ij}(\omega) = 0$ for all $\omega \in [-\pi, \pi]$;
   - $\pi_{ij}^{\mathrm{g}}(\omega) = 0$ for all $\omega \in [-\pi, \pi]$;
   - $(A_k)_{ij} = 0$ for every lag $k \in \{1, \dots, p\}$.

**Proof sketch.** Part 1 follows directly from dividing $|A_{ij}(\omega)|^2$ (or $\sigma_{ii}^{-1}|A_{ij}(\omega)|^2$) by its column sum, which is strictly positive by invertibility of $A(\omega)$. For part 2, since $i \ne j$, $A_{ij}(\omega) = -\sum_{k=1}^p (A_k)_{ij} e^{-i\omega k}$ is a finite trigonometric polynomial in $\omega$; by orthogonality of the Fourier modes $\{e^{-i\omega k}\}_{k=1}^p$ on $[-\pi, \pi]$, $A_{ij}(\omega) \equiv 0$ iff $(A_k)_{ij} = 0$ for every $k \in \{1, \dots, p\}$.

## Depends on

- [Partial Directed Coherence (PDC) and generalized PDC](partial-directed-coherence.md)

## Proof depends on

- [Partial Directed Coherence (PDC) and generalized PDC](partial-directed-coherence.md)

## Sources

- L. A. Baccalá and K. Sameshima, "Partial directed coherence: a new concept in neural structure determination", *Biological Cybernetics* 84(6) (2001), 463–474, Section 2.3 and Section 3, [doi:10.1007/PL00007990](https://doi.org/10.1007/PL00007990).
