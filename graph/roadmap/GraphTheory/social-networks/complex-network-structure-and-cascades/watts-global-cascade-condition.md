# Watts global cascade condition on configuration-model networks

In the Watts threshold cascade on a configuration model with finite second moment and i.i.d. thresholds $\varphi_v \in (0, 1]$ ($\rho_k = \mathbb{P}(\varphi_v \le 1/k)$), a single random seed triggers a linear-size global cascade with positive limiting probability whenever $\sum_{k=1}^\infty k(k - 1)\rho_k p_k > \langle k \rangle$.

## Statement

Let $\mathrm{CM}_n(\mathbf{d}^{(n)})$ satisfy the Molloy–Reed regularity hypotheses with limiting degree distribution $(p_k)_{k \ge 0}$, $0 < \langle k \rangle < \infty$, $\langle k^2 \rangle < \infty$, empirical second-moment convergence $\frac{1}{n}\sum_{i=1}^n (d_i^{(n)})^2 \to \langle k^2 \rangle$, $\sum_{i=1}^n (d_i^{(n)})^3 = O(n)$, and $p_2 < 1$. Assign each vertex $v$ an i.i.d. threshold $\varphi_v \in (0, 1]$ with CDF $F$, independent of $\mathrm{CM}_n(\mathbf{d}^{(n)})$, and put $\rho_k = F(1/k) = \mathbb{P}(\varphi_v \le 1/k)$ for $k \ge 1$. Define the **vulnerable branching factor**

$$
R_{\mathrm{vuln}} = \frac{1}{\langle k \rangle} \sum_{k=1}^\infty k(k - 1) \rho_k p_k.
$$

Activate a single uniformly random seed vertex $v_0$ ($A_0 = \{v_0\}$) and let $A_\infty$ be the final active set of the Watts threshold cascade.

1. (**Supercritical cascade window.**) If $R_{\mathrm{vuln}} > 1$ (equivalently $\sum_{k=1}^\infty k(k - 1)\rho_k p_k > \langle k \rangle$), then there exist constants $c > 0$ and $\eta > 0$ such that

    $$
    \liminf_{n \to \infty} \mathbb{P}\bigl(|A_\infty| \ge c n\bigr) \ge \eta > 0.
    $$

2. (**Subcritical stability against single seeds.**) Under the same configuration-model hypotheses, if $R_{\mathrm{vuln}} < 1$, then from a single random seed vertex $|A_\infty| / n \xrightarrow{\mathbb{P}} 0$ as $n \to \infty$.

## Proof idea

A vertex of degree $k \ge 1$ activates from a single active neighbor precisely when it is vulnerable (probability $\rho_k$). Restricting $\mathrm{CM}_n(\mathbf{d}^{(n)})$ to the vulnerable subgraph (retaining each degree-$k$ vertex independently with probability $\rho_k$) is a heterogeneous site percolation whose excess-degree branching mean is $R_{\mathrm{vuln}}$. When $R_{\mathrm{vuln}} > 1$, the vulnerable subgraph contains a giant component of linear order $\Theta(n)$ w.h.p. by the configuration-model site-percolation criterion; whenever the seed vertex belongs to or adjoins that giant vulnerable cluster (which occurs with strictly positive limiting probability), every vertex in that cluster activates, forcing $|A_\infty| = \Omega(n)$. Conversely, when $R_{\mathrm{vuln}} < 1$, on locally tree-like neighborhoods any non-vulnerable vertex requires at least two active neighbors, which cannot occur before a cycle is closed, so the cascade from one seed stays contained in the subcritical vulnerable component of size $o_p(n)$.

## Depends on

- [Watts fractional-threshold cascade model](watts-threshold-cascade-model.md)
- [Molloy–Reed giant-component criterion](molloy-reed-giant-component-criterion.md)

## Proof depends on

- [Watts fractional-threshold cascade model](watts-threshold-cascade-model.md)
- [Percolation robustness threshold on configuration-model networks](cohen-havlin-percolation-robustness-threshold.md)
- [Galton–Watson extinction criterion](../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Sources

- D. J. Watts, ["A simple model of global cascades on random networks"](https://doi.org/10.1073/pnas.082090499), *Proceedings of the National Academy of Sciences* 99 (2002), no. 9, 5766–5771, Equations (2)–(5).
- M. Lelarge, ["Diffusion and cascading behavior in random networks"](https://doi.org/10.1016/j.geb.2012.03.009), *Games and Economic Behavior* 75 (2012), no. 2, 752–775, Section 3 (threshold cascade criterion on configuration models).
- J. P. Gleeson and D. J. Cahalane, ["Seed size strongly affects cascades on random networks"](https://doi.org/10.1103/PhysRevE.75.056103), *Physical Review E* 75 (2007), 056103.
