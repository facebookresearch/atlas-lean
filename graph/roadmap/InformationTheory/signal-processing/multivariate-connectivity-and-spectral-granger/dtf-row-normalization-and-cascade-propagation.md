# Row normalization of DTF and three-channel cascade separation from PDC

Squared DTF values sum to one across all inflows into any target channel, and on a synthetic three-channel cascade $1 \to 2 \to 3$ DTF is strictly positive on the indirect link $1 \to 3$ whereas PDC vanishes identically.

**Theorem.** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a stable causal $d$-channel $\mathrm{MVAR}(p)$ process ($d \ge 2$) with Directed Transfer Function $\gamma_{ij}(\omega)$.

1. **Row normalization (inflow partition):** For every target channel $i \in \{1, \dots, d\}$ and every $\omega \in [-\pi, \pi]$,

$$
0 \le |\gamma_{ij}(\omega)|^2 \le 1, \qquad \sum_{j=1}^d |\gamma_{ij}(\omega)|^2 = 1.
$$

2. **Exact separation of direct (PDC) and total (DTF) influence on a cascade:** Consider the synthetic 3-channel $\mathrm{MVAR}(1)$ cascade ($a, b \in \mathbb{R} \setminus \{0\}$, $\Sigma = I_3$):

$$
X_{1,t} = \varepsilon_{1,t}, \qquad X_{2,t} = a X_{1,t-1} + \varepsilon_{2,t}, \qquad X_{3,t} = b X_{2,t-1} + \varepsilon_{3,t}.
$$

The companion matrix is nilpotent (spectral radius $0 < 1$), so the process is strictly stable with

$$
A(\omega) = \begin{pmatrix} 1 & 0 & 0 \\ -a e^{-i\omega} & 1 & 0 \\ 0 & -b e^{-i\omega} & 1 \end{pmatrix}, \qquad H(\omega) = A(\omega)^{-1} = \begin{pmatrix} 1 & 0 & 0 \\ a e^{-i\omega} & 1 & 0 \\ a b e^{-2i\omega} & b e^{-i\omega} & 1 \end{pmatrix}.
$$

For the indirect pair $1 \to 3$ at every frequency $\omega \in [-\pi, \pi]$,

$$
\pi_{31}(\omega) = 0, \qquad \bigl|\gamma_{31}(\omega)\bigr|^2 = \frac{a^2 b^2}{1 + b^2 + a^2 b^2} > 0.
$$

**Proof sketch.** Part 1 is immediate from dividing $|H_{ij}(\omega)|^2$ by its nonzero row norm squared. For part 2, multiplying $A(\omega)$ and $H(\omega)$ directly verifies $A(\omega) H(\omega) = I_3$. Because $A_{31}(\omega) \equiv 0$, $\pi_{31}(\omega) \equiv 0$, whereas row $3$ of $H(\omega)$ has squared norm $|a b e^{-2i\omega}|^2 + |b e^{-i\omega}|^2 + 1 = 1 + b^2 + a^2 b^2$, giving $|\gamma_{31}(\omega)|^2 = a^2 b^2 / (1 + b^2 + a^2 b^2) > 0$.

## Depends on

- [Partial Directed Coherence (PDC) and generalized PDC](partial-directed-coherence.md)
- [Directed Transfer Function (DTF)](directed-transfer-function.md)

## Proof depends on

- [Partial Directed Coherence (PDC) and generalized PDC](partial-directed-coherence.md)
- [Column normalization and direct Granger-causality characterization of PDC](pdc-column-normalization-and-direct-causality.md)
- [Directed Transfer Function (DTF)](directed-transfer-function.md)

## Sources

- L. A. Baccalá and K. Sameshima, "Partial directed coherence: a new concept in neural structure determination", *Biological Cybernetics* 84(6) (2001), 463–474, Section 3, [doi:10.1007/PL00007990](https://doi.org/10.1007/PL00007990).
- M. Kamiński, M. Ding, W. A. Truccolo and S. L. Bressler, "Evaluating causal relations in neural systems: Granger causality, directed transfer function and statistical assessment of significance", *Biological Cybernetics* 85(2) (2001), 145–157, [doi:10.1007/s004220000235](https://doi.org/10.1007/s004220000235).
