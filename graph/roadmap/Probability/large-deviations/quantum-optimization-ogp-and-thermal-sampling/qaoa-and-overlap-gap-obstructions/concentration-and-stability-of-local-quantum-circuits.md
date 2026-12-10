# Concentration bounds for bounded-depth QAOA and local quantum circuits

Output Hamming weights and classical local Hamiltonian energies of QAOA states at depth $p = o(\log\log n)$ concentrate sub-exponentially around their medians via local polynomial approximations, while constant-depth QAOA energies on sparse hypergraphs and dense spin-glass models concentrate over both disorder and quantum measurement.

1. (Sub-exponential concentration of $o(\log\log n)$-depth QAOA states, Anshu and Metger 2023, Theorem 4.1 and Corollaries 4.7–4.8) Let $H = \sum_i H_i$ be a classical local Hamiltonian on $n$ qubits obeying the bounded-influence condition $\|H_S\| \le C n^{\alpha_1} |S|^{1 - \alpha_1}$ for all $S \subseteq [n]$ ($\alpha_1 \in (0, 1)$), let $\rho_p$ be the depth-$p$ QAOA state for $H$ with $p = o(\log\log n)$, and let $G = \sum_i G_i$ be any classical local Hamiltonian satisfying $\|G_S\| \le D n^{\alpha_0} |S|^{1 - \alpha_0}$ for all $S \subseteq [n]$. Denote by $W_{\rho_p}$ the computational-basis Hamming weight and by $E_{\rho_p}$ the measured energy of $G$ in state $\rho_p$, with medians $m$ and $E$ respectively. Then for sufficiently large $n$ and $p$ (with $c_1 > 0$ from Theorem 4.1),

$$
\Pr\!\left[\bigl|W_{\rho_p} - m\bigr| > c_1^p n^{1 - (1 - \alpha_1)^p / 4}\right] \le 128 \exp\!\left(-\frac{n^{1/8}}{2}\right),
$$

and

$$
\Pr\!\left[\bigl|E_{\rho_p} - E\bigr| > 2 D c_1^{p(1 - \alpha_0)} n^{1 - (1 - \alpha_1)^p (1 - \alpha_0)/4}\right] \le 128 \exp\!\left(-\frac{n^{1/8}}{2}\right).
$$

2. (Disorder and measurement concentration at constant depth, Basso–Gamarnik–Mei–Zhou 2022, §3) For constant-depth QAOA on large sparse hypergraphs and the dense $q$-spin models $\mathcal{G}_q$, both the instance-to-instance variance and the quantum-measurement variance of the normalized energy vanish as $N \to \infty$.

## Depends on

- [QAOA light-cone locality theorem](qaoa-light-cone-locality-theorem.md)

## Proof depends on

- [QAOA light-cone locality theorem](qaoa-light-cone-locality-theorem.md)
- [Large-N QAOA energy limit on pure q-spin models and large-girth regular graphs](qaoa-p-spin-large-n-energy-limit.md)

## Sources

- A. Anshu and T. Metger, *Concentration bounds for quantum states and limitations on the QAOA from polynomial approximations*, Quantum 7 (2023), 999, Corollary 3.2, Theorem 4.1, and Corollaries 4.7–4.8, [DOI:10.22331/q-2023-05-11-999](https://doi.org/10.22331/q-2023-05-11-999), [arXiv:2209.02715](https://arxiv.org/abs/2209.02715).
- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, in Proceedings of the 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2022), 335–343, §3, [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039), [arXiv:2204.10306](https://arxiv.org/abs/2204.10306).
