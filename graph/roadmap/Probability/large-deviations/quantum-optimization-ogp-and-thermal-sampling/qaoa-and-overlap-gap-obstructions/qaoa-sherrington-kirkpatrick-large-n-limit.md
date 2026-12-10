# Infinite-size QAOA expected energy on the Sherrington–Kirkpatrick model

For any fixed depth $p \ge 1$ and fixed angles $(\boldsymbol{\gamma}, \boldsymbol{\beta})$, the disorder-averaged QAOA energy per spin on the Sherrington–Kirkpatrick model converges as $N \to \infty$ to an explicit $O(16^p)$-computable recursive limit $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$.

Consider the Sherrington–Kirkpatrick cost Hamiltonian $C_{\mathrm{SK}}(z) = \frac{1}{\sqrt{N}} \sum_{1 \le j < k \le N} J_{jk} z_j z_k$ on $z \in \{-1, +1\}^N$ with i.i.d. couplings $J_{jk}$ having mean $0$, variance $1$, and finite moments (e.g., standard Gaussian or Rademacher $J_{jk} \in \{-1, +1\}$). Fix any depth $p \ge 1$ and angles $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in \mathbb{R}^{2p}$, and let $|\boldsymbol{\gamma}, \boldsymbol{\beta}\rangle$ be the corresponding QAOA state for $C_{\mathrm{SK}}$.

1. (Exact infinite-size limit) The disorder-averaged energy per spin converges as $N \to \infty$:

$$
\lim_{N \to \infty} \mathbb{E}_J\!\left[\frac{1}{N} \langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_{\mathrm{SK}} | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle\right] = V_p(\boldsymbol{\gamma}, \boldsymbol{\beta}),
$$

where $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ is determined explicitly by a finite $(2p+1)$-step algebraic recursion over configuration-index vectors in $\{-1, +1\}^{2p+1}$ (computable in $O(16^p)$ operations, independent of $N$).
2. (Concentration across instances and measurements) Both the variance over the disorder $J$ and the quantum measurement variance of $C_{\mathrm{SK}} / N$ vanish as $N \to \infty$: $\operatorname{Var}_J\bigl(\frac{1}{N}\langle C_{\mathrm{SK}} \rangle\bigr) = O(1/N)$ and $\frac{1}{N^2}\mathbb{E}_J[\langle C_{\mathrm{SK}}^2 \rangle - \langle C_{\mathrm{SK}} \rangle^2] = O(1/N)$.

## Proof sketch

Insert $2p + 1$ resolutions of the computational basis into $\langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_{\mathrm{SK}} | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle$, so each coupling $J_{jk}$ multiplies a phase $\exp(i \frac{J_{jk}}{\sqrt{N}} \sum_{r=1}^p \gamma_r (z_j^{[r]} z_k^{[r]} - z_j^{[-r]} z_k^{[-r]}))$. Taking $\mathbb{E}_J$ independently over all $\binom{N}{2}$ pairs yields a multinomial sum over empirical counts $n_{\mathbf{a}}$ of $(2p+1)$-bit histories $\mathbf{a} \in \{-1, +1\}^{2p+1}$ weighted by $\exp(-\frac{1}{2N} \sum_{\mathbf{a}, \mathbf{b}} n_{\mathbf{a}} n_{\mathbf{b}} \Phi(\mathbf{a}, \mathbf{b})^2)$. A saddle-point / inductive elimination over time layers collapses the sum to a unique factorized recursive formula $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$.

## Depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)
- [The Parisi formula for the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md)

## Proof depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)

## Sources

- E. Farhi, J. Goldstone, S. Gutmann, and L. Zhou, *The Quantum Approximate Optimization Algorithm and the Sherrington-Kirkpatrick Model at Infinite Size*, Quantum 6 (2022), 759, Theorems 1–2 and §3–§4, [DOI:10.22331/q-2022-07-07-759](https://doi.org/10.22331/q-2022-07-07-759).
