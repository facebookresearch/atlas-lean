# Infinite-size QAOA performance on pure p-spin and large-girth MaxCut models

The infinite-size QAOA energy recursion extends to pure $q$-spin glass models and large-girth $D$-regular MaxCut graphs, showing universal equivalence of $D \to \infty$ large-girth regular MaxCut and the Sherrington–Kirkpatrick QAOA energy at every fixed depth $p$.

Fix an integer QAOA depth $p \ge 1$ and angles $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in \mathbb{R}^{2p}$.

1. (Pure $q$-spin glass limit) For any integer $q \ge 2$ and the pure $q$-spin Hamiltonian $H_{N, q}(z) = \sqrt{\frac{q!}{2 N^{q-1}}} \sum_{1 \le i_1 < \dots < i_q \le N} J_{i_1 \cdots i_q} z_{i_1} \cdots z_{i_q}$ with i.i.d. standard Gaussian couplings, the disorder-averaged depth-$p$ QAOA energy per spin $\lim_{N \to \infty} \mathbb{E}_J[\langle \boldsymbol{\gamma}, \boldsymbol{\beta} | H_{N, q}/N | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle]$ converges to an explicit finite recursion $V_{p, q}(\boldsymbol{\gamma}, \boldsymbol{\beta})$, with $O(1/N)$ concentration.
2. (Large-girth $D$-regular MaxCut universality) Let $G_D$ be any $D$-regular graph of girth strictly greater than $2p + 1$, with $C_{\mathrm{MaxCut}} = \sum_{\{u,v\} \in E(G_D)} \frac{1}{2}(I - Z_u Z_v)$, and rescale the angles as $\gamma_j = 2\tilde{\gamma}_j / \sqrt{D}$ (accounting for the factor $1/2$ in $C_{\mathrm{MaxCut}}$ relative to $C_{\mathrm{SK}}$). Then the excess cut fraction over $1/2$ satisfies

$$
\lim_{D \to \infty} \sqrt{D} \left(\frac{\langle 2\tilde{\boldsymbol{\gamma}}/\sqrt{D}, \boldsymbol{\beta} | C_{\mathrm{MaxCut}} | 2\tilde{\boldsymbol{\gamma}}/\sqrt{D}, \boldsymbol{\beta} \rangle}{|E(G_D)|} - \frac{1}{2}\right) = V_p(\tilde{\boldsymbol{\gamma}}, \boldsymbol{\beta})
$$

(equivalently, under $\gamma_j = \tilde{\gamma}_j / \sqrt{D}$ the limit equals $V_p(\tilde{\boldsymbol{\gamma}}/2, \boldsymbol{\beta})$), matching the infinite-size Sherrington–Kirkpatrick QAOA energy $V_p$ at every fixed depth $p \ge 1$.

## Proof sketch

For large-girth $D$-regular graphs, the radius-$p$ neighborhood of every edge is a deterministic $D$-regular tree, so the QAOA expectation satisfies a tree-level message-passing iteration over $(2p+1)$-bit histories. Rescaling $\gamma_j = 2\tilde{\gamma}_j / \sqrt{D}$ (so each edge phase $-i \gamma_j \frac{1}{2}(I - Z_u Z_v)$ carries coupling $\tilde{\gamma}_j / \sqrt{D}$ on $Z_u Z_v$) and taking $D \to \infty$ turns the binomial branching factor into a Gaussian exponential identical to the Sherrington–Kirkpatrick recursion (for $p = 1$, both sides give $\tilde{\gamma} e^{-2\tilde{\gamma}^2} \sin(4\beta)$); the $q$-spin case replaces pairwise products $z_j z_k$ with $q$-fold products in the multinomial expansion.

## Depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Infinite-size QAOA expected energy on the Sherrington–Kirkpatrick model](qaoa-sherrington-kirkpatrick-large-n-limit.md)

## Proof depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Infinite-size QAOA expected energy on the Sherrington–Kirkpatrick model](qaoa-sherrington-kirkpatrick-large-n-limit.md)

## Sources

- J. Basso, E. Farhi, K. Marwaha, B. Villalonga, and L. Zhou, *The Quantum Approximate Optimization Algorithm at High Depth for MaxCut on Large-Girth Regular Graphs and the Sherrington-Kirkpatrick Model*, TQC 2022, LIPIcs 232 (2022), 7:1–7:21, Theorems 1–2, [DOI:10.4230/LIPIcs.TQC.2022.7](https://doi.org/10.4230/LIPIcs.TQC.2022.7).
- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, in 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2022), 335–343, Theorem 1, [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039).
