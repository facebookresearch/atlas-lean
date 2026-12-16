# Non-asymptotic iteration complexity and log-domain stabilization of Sinkhorn's algorithm

To compute an $\eta$-approximate unregularized discrete optimal transport plan between $n$-point distributions with cost bound $M = \|C\|_\infty$, Sinkhorn's algorithm with $\varepsilon = \eta / (4 \log n)$ achieves $O(M^2 \eta^{-2} \log n)$ iterations ($O(n^2 M^2 \eta^{-2} \log n)$ arithmetic operations) and avoids numerical underflow via log-sum-exp potential updates.

**Theorem (Altschuler–Weed–Rigollet, 2017; Dvurechensky–Gasnikov–Kroshnin, 2018; Peyré–Cuturi, 2019).** Let $a, b \in \Delta_n$ be positive probability vectors on $\{1, \dots, n\}$, let $C \in [0, M]^{n \times n}$ with $M = \|C\|_\infty > 0$, and let $\eta > 0$ be an additive accuracy target.

1. **Log-domain stabilization:** Writing $u_i = e^{f_i / \varepsilon}$ and $v_j = e^{g_j / \varepsilon}$, the Sinkhorn scaling steps $u^{(k+1)} = a \oslash (K v^{(k)})$ and $v^{(k+1)} = b \oslash (K^\top u^{(k+1)})$ are mathematically identical to the log-domain soft-min iterations

$$
f_i^{(k+1)} = \varepsilon \log a_i - \varepsilon \log \sum_{j=1}^n \exp\!\left(\frac{g_j^{(k)} - C_{ij}}{\varepsilon}\right), \qquad g_j^{(k+1)} = \varepsilon \log b_j - \varepsilon \log \sum_{i=1}^n \exp\!\left(\frac{f_i^{(k+1)} - C_{ij}}{\varepsilon}\right),
$$

which evaluate stably for arbitrarily small $\varepsilon > 0$ via the log-sum-exp shift $\log \sum_j e^{z_j} = z_{\max} + \log \sum_j e^{z_j - z_{\max}}$.
2. **Non-asymptotic iteration complexity:** Choosing $\varepsilon := \frac{\eta}{4 \log n}$, running Sinkhorn until the marginal $\ell^1$ error satisfies $\|P^{(k)} \mathbf{1} - a\|_1 + \|(P^{(k)})^\top \mathbf{1} - b\|_1 \le \frac{\eta}{8 M}$, and projecting $P^{(k)}$ to a feasible plan $\widehat{P} \in \Pi(a, b)$ via the $O(n^2)$ rounding algorithm of Altschuler–Weed–Rigollet produces $\widehat{P}$ satisfying $\langle C, \widehat{P} \rangle \le \mathrm{OT}_0(a, b) + \eta$ in at most $O(M^3 \eta^{-3} \log n)$ iterations via the direct dual-ascent analysis (Altschuler–Weed–Rigollet, 2017), improved to $O(M^2 \eta^{-2} \log n)$ iterations (and $O(n^2 M^2 \eta^{-2} \log n)$ total arithmetic operations) by Dvurechensky–Gasnikov–Kroshnin (2018).

**Proof sketch.** Substituting $u = e^{f/\varepsilon}$ and $v = e^{g/\varepsilon}$ into $u_i = a_i / \sum_j e^{-C_{ij}/\varepsilon} v_j$ and taking $\varepsilon \log$ gives (1) identically. For (2), each alternating Sinkhorn step increases the dual objective by at least $D_{\mathrm{KL}}(a \,\|\, r_k) \ge \frac{1}{2}\|r_k - a\|_1^2$ by Pinsker's inequality. With an initial dual suboptimality gap of $O(M/\varepsilon)$ and per-step gain $\Omega((\eta / M)^2)$, telescoping gives $O((M/\varepsilon) (M/\eta)^2) = O(M^3 \eta^{-3} \log n)$ iterations (Altschuler–Weed–Rigollet, 2017); bounding the dual potential oscillation explicitly by $O(M)$ sharpens the iteration complexity to $O(M^2 \eta^{-2} \log n)$ (Dvurechensky–Gasnikov–Kroshnin, 2018). The entropic bias is at most $\varepsilon \cdot 2\log n = \eta/2$, and rounding adds at most $2 M (\|r_k - a\|_1 + \|c_k - b\|_1) \le \eta/2$, yielding total error $\le \eta$.

## Depends on

- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)
- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)
- [Zero-regularization convergence of entropic optimal transport](entropic-ot-vanishing-regularization-limit.md)

## Proof depends on

- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)
- [Pinsker's inequality](../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-tv-dist-sq-div-two-le-kl-div.md)

## Sources

- J. Altschuler, J. Weed, and P. Rigollet, *Near-linear time approximation algorithms for optimal transport via Sinkhorn iteration*, Adv. Neural Inf. Process. Syst. (NeurIPS) 30 (2017), 1964–1974: Section 3, Theorem 1.
- P. Dvurechensky, A. Gasnikov, and A. Kroshnin, *Computational optimal transport: complexity by accelerated gradient descent is better than by Sinkhorn's algorithm*, Proc. 35th ICML, PMLR 80 (2018), 1367–1376: Section 2, Theorem 1.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.4.
