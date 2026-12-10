# Large-N QAOA energy limit on pure q-spin models and large-girth regular graphs

Fixed-depth QAOA on the pure $q$-spin model $\mathcal{G}_q$ has an exact $N \to \infty$ energy limit $V_p(\mathcal{G}_q, \boldsymbol{\gamma}, \boldsymbol{\beta})$ with vanishing variances, and on large-girth $(D+1)$-regular MaxCut graphs the $D \to \infty$ coefficient $\nu_p$ equals the SK limit $V_p$.

1. (Pure $q$-spin model $\mathcal{G}_q$, Basso–Gamarnik–Mei–Zhou 2022, Theorem 1) Let $H_{N, q}(z) = \sum_{i_1, \dots, i_q = 1}^{N} J_{i_1 \cdots i_q} z_{i_1} \cdots z_{i_q}$ on $z \in \{-1, +1\}^N$ with i.i.d. couplings $J_{i_1 \cdots i_q} \sim \mathcal{N}(0, N^{-(q-1)})$ ($q \ge 2$). For every fixed depth $p \ge 1$ and angles $(\boldsymbol{\gamma}, \boldsymbol{\beta})$, there is an explicit finite-recursion limit $V_p(\mathcal{G}_q, \boldsymbol{\gamma}, \boldsymbol{\beta})$ such that $\lim_{N \to \infty} \mathbb{E}_J[\langle \boldsymbol{\gamma}, \boldsymbol{\beta} | H_{N, q} / N | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle] = V_p(\mathcal{G}_q, \boldsymbol{\gamma}, \boldsymbol{\beta})$, and both the instance variance and the measurement variance of $H_{N, q}/N$ vanish as $N \to \infty$.
2. (Large-girth $(D+1)$-regular MaxCut to SK equivalence, Basso–Farhi–Marwaha–Villalonga–Zhou 2022, Theorem 1 and Eq. (5.1)) On any $(D+1)$-regular graph $G = (V, E)$ of girth strictly greater than $2p + 1$, the depth-$p$ QAOA MaxCut fraction satisfies

$$
\frac{1}{|E|} \langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_{\mathrm{MC}} | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle = \frac{1}{2} + \frac{\nu_p(D, \boldsymbol{\gamma}, \boldsymbol{\beta})}{\sqrt{D}},
$$

and its large-degree limit $\nu_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) := \lim_{D \to \infty} \nu_p(D, \boldsymbol{\gamma}, \boldsymbol{\beta})$ satisfies $\nu_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) = V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ for every depth $p \ge 1$ and all parameters $(\boldsymbol{\gamma}, \boldsymbol{\beta})$.

## Depends on

- [Large-N limit of fixed-depth QAOA on the Sherrington–Kirkpatrick model](qaoa-sherrington-kirkpatrick-large-n-limit.md)
- [QAOA light-cone locality theorem](qaoa-light-cone-locality-theorem.md)

## Proof depends on

- [Large-N limit of fixed-depth QAOA on the Sherrington–Kirkpatrick model](qaoa-sherrington-kirkpatrick-large-n-limit.md)
- [QAOA light-cone locality theorem](qaoa-light-cone-locality-theorem.md)

## Expansion

Decompose into: (a) multinomial configuration-basis recursion for $\mathbb{E}_J[\langle H_{N, q}/N \rangle]$ and second-moment concentration on $\mathcal{G}_q$ (Basso–Gamarnik–Mei–Zhou, Theorem 1); (b) Bethe-tree iteration for $\nu_p(D, \boldsymbol{\gamma}, \boldsymbol{\beta})$ on $(D+1)$-regular graphs of girth $> 2p+1$ (Basso–Farhi–Marwaha–Villalonga–Zhou, §3); and (c) identification of the $D \to \infty$ tree iteration $\nu_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ with the SK iteration $V_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ (Theorem 1, Eq. (4.3)).

## Sources

- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, in Proceedings of the 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2022), 335–343, Theorem 1 and Eq. (18), [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039), [arXiv:2204.10306](https://arxiv.org/abs/2204.10306).
- J. Basso, E. Farhi, K. Marwaha, B. Villalonga, and L. Zhou, *The Quantum Approximate Optimization Algorithm at high depth for MaxCut on large-girth regular graphs and the Sherrington-Kirkpatrick model*, in 17th Conference on the Theory of Quantum Computation, Communication and Cryptography (TQC 2022), LIPIcs 232 (2022), 7:1–7:21, §3, Theorem 1 (Eq. (4.3)), and Eq. (5.1), [DOI:10.4230/LIPIcs.TQC.2022.7](https://doi.org/10.4230/LIPIcs.TQC.2022.7), [arXiv:2110.14206](https://arxiv.org/abs/2110.14206).
