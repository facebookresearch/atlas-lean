# OGP obstruction to low-depth local quantum algorithms

Coupled overlap-gap properties obstruct low-depth QAOA both on sparse random even-arity Max-$q$-XOR hypergraphs up to logarithmic depth $2p + 1 \le (1 - \tau) \log n / \log(d(q - 1)/\ln 2)$ and on dense pure even $q$-spin models $\mathcal{G}_q$ at every fixed depth $p$.

1. (Sparse Max-$q$-XOR barrier, Chou, Love, Sandhu, and Shi 2022, Theorems 4.2–4.4) For every even $q \ge 4$ there is $\eta_0 > 0$ such that for every $\tau \in (0, 1)$ there exist $d_0, n_0$ with the following property: for a random Max-$q$-XOR instance $\Psi$ on a random $d$-sparse $q$-uniform hypergraph (with Poisson($d$) vertex degrees) on $n \ge n_0$ vertices with $d \ge d_0$, and the output $\sigma$ of any generic $p$-local algorithm (depth-$p$ QAOA included) with $2p + 1 \le (1 - \tau) \log n / \log\bigl(d(q - 1)/\ln 2\bigr)$,

$$
\Pr\!\left[\mathrm{val}_\Psi(\sigma) \ge (1 - \eta_0) \, \mathrm{val}_\Psi\right] \le e^{-O(n^\gamma)}
$$

for some $\gamma > 0$, where $\mathrm{val}_\Psi$ is the optimal value of $\Psi$.

2. (Dense $q$-spin barrier, Basso, Gamarnik, Mei, and Zhou 2022, Theorem 4) For every even $q \ge 4$, every fixed depth $p \ge 1$, and all parameters $(\boldsymbol{\gamma}, \boldsymbol{\beta})$,

$$
V_p(\mathcal{G}_q, \boldsymbol{\gamma}, \boldsymbol{\beta}) \le \eta_{\mathrm{OGP}}(\mathcal{G}_q) < \eta_{\mathrm{OPT}}(\mathcal{G}_q),
$$

so constant-depth QAOA is strictly bounded away from the optimal energy density $\eta_{\mathrm{OPT}}(\mathcal{G}_q)$.

## Depends on

- [Multi-overlap-gap property (m-OGP) in even p-spin models](multi-ogp-in-even-p-spin-models.md)
- [Concentration bounds for bounded-depth QAOA and local quantum circuits](concentration-and-stability-of-local-quantum-circuits.md)
- [Large-N QAOA energy limit on pure q-spin models and large-girth regular graphs](qaoa-p-spin-large-n-energy-limit.md)

## Proof depends on

- [Multi-overlap-gap property (m-OGP) in even p-spin models](multi-ogp-in-even-p-spin-models.md)
- [Concentration bounds for bounded-depth QAOA and local quantum circuits](concentration-and-stability-of-local-quantum-circuits.md)
- [Large-N QAOA energy limit on pure q-spin models and large-girth regular graphs](qaoa-p-spin-large-n-energy-limit.md)

## Expansion

Decompose into: (a) coupled $m$-instance Gaussian/hypergraph interpolation preserving the marginal law while interpolating from $m$ identical copies to $m$ independent copies; (b) overlap-continuity and concentration along the interpolation for $p$-local algorithms; (c) extraction of $m$ solutions in the forbidden overlap band by discrete intermediate-value selection, extending to $p \le c \log n$ on sparse random hypergraphs via Chou–Love–Sandhu–Shi's concentration theorems and to $p = o(\log\log n)$ on dense models via Anshu–Metger (Corollaries 4.7–4.8); and (d) contradiction against the coupled OGP / $m$-OGP bound.

## Sources

- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, in Proceedings of the 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2022), 335–343, Theorem 4, [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039), [arXiv:2204.10306](https://arxiv.org/abs/2204.10306).
- C.-N. Chou, P. J. Love, J. S. Sandhu, and J. Shi, *Limitations of local quantum algorithms on random Max-k-XOR and beyond*, in 49th International Colloquium on Automata, Languages, and Programming (ICALP 2022), LIPIcs 229 (2022), 41:1–41:20, Theorems 4.2–4.4 (arXiv), [DOI:10.4230/LIPIcs.ICALP.2022.41](https://doi.org/10.4230/LIPIcs.ICALP.2022.41), [arXiv:2108.06049](https://arxiv.org/abs/2108.06049).
- A. Anshu and T. Metger, *Concentration bounds for quantum states and limitations on the QAOA from polynomial approximations*, Quantum 7 (2023), 999, Theorem 4.1 and Corollaries 4.7–4.8, [DOI:10.22331/q-2023-05-11-999](https://doi.org/10.22331/q-2023-05-11-999), [arXiv:2209.02715](https://arxiv.org/abs/2209.02715).
