# Large-N limit of fixed-depth QAOA on the Sherrington–Kirkpatrick model

For fixed depth $p \ge 1$ and angles $(\boldsymbol{\gamma}, \boldsymbol{\beta})$, the expected QAOA energy per spin on the Sherrington–Kirkpatrick model converges as $N \to \infty$ to an explicit $N$-independent iterative formula $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ computable in $O(16^p)$ operations, with both instance and measurement variances vanishing as $N \to \infty$.

Let $C_{\mathrm{SK}}(z) := \frac{1}{\sqrt{N}} \sum_{1 \le j < k \le N} J_{jk} z_j z_k$ on $z \in \{-1, +1\}^N$ with i.i.d. couplings $J_{jk}$ drawn from a symmetric distribution ($J_{jk}$ and $-J_{jk}$ equal in law) with mean $0$ and variance $1$, and let $|\boldsymbol{\gamma}, \boldsymbol{\beta}\rangle_J$ be the depth-$p$ QAOA state for $C_{\mathrm{SK}}$ at fixed angles $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in \mathbb{R}^p \times \mathbb{R}^p$.

Then for every fixed $p \ge 1$ and $(\boldsymbol{\gamma}, \boldsymbol{\beta})$:

$$
\lim_{N \to \infty} \mathbb{E}_J\!\left[\frac{1}{N} \langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_{\mathrm{SK}} | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle_J\right] = V_p(\boldsymbol{\gamma}, \boldsymbol{\beta}),
$$

where $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ is given by the explicit iterative formula of Farhi, Goldstone, Gutmann, and Zhou (2022, §4, Eqs. (23)–(33)) over configurations in $\{-1, +1\}^{2p}$, computable in $O(16^p)$ operations independently of $N$. Moreover, the energy per spin concentrates over both disorder and quantum measurement: $\operatorname{Var}_J\bigl(\frac{1}{N} \langle C_{\mathrm{SK}} \rangle\bigr) \to 0$ and $\frac{1}{N^2} \mathbb{E}_J[\langle C_{\mathrm{SK}}^2 \rangle - \langle C_{\mathrm{SK}} \rangle^2] \to 0$ as $N \to \infty$.

## Depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)

## Proof depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Sherrington–Kirkpatrick Hamiltonian](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/hamiltonian.md)
- [Free energy of the SK model](../../../../StatisticalMechanics/spin-glasses/sherrington-kirkpatrick-model/free-energy.md)

## Expansion

Decompose into: (a) configuration-basis expansion of $\mathbb{E}_J[\langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_{\mathrm{SK}} | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle_J / N]$ into $2p$-dimensional multinomial sums over $\{-1, +1\}^{2p}$; (b) iterative saddle-point evaluation yielding $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ in $O(16^p)$ steps (Farhi et al., §4, Eqs. (23)–(33) and §6); and (c) second-moment calculation proving $\lim_{N \to \infty} \mathbb{E}_J[\langle (C_{\mathrm{SK}}/N)^2 \rangle] = V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})^2$ and vanishing of both instance and measurement variances (§4, Corollary (Concentration)).

## Sources

- E. Farhi, J. Goldstone, S. Gutmann, and L. Zhou, *The Quantum Approximate Optimization Algorithm and the Sherrington-Kirkpatrick model at infinite size*, Quantum 6 (2022), 759, §3–§4 (Theorem and Corollary (Concentration), Eqs. (14)–(33)), [DOI:10.22331/q-2022-07-07-759](https://doi.org/10.22331/q-2022-07-07-759), [arXiv:1910.08187](https://arxiv.org/abs/1910.08187).
