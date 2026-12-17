# Path fluctuations of the log-gamma polymer without boundary

For the log-gamma polymer with i.i.d. bulk weights only and a fixed endpoint, the transversal fluctuations of the path are at most of order $N^{2/3}$.

Fix $\mu > 0$ and take the [log-gamma polymer](log-gamma-polymer-with-boundary-weights.md) without boundary: weights $\{Y_{i,j} : i, j \in \mathbb{N}\}$ i.i.d. with $Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1)$, quenched polymer measures $Q^\omega_{(1,1),(m,n)}$ on the up-right paths $x = (x_k)$ from $(1,1)$ to $(m,n)$, and annealed measures $P_{(1,1),(m,n)} = \mathbb{E}\, Q^\omega_{(1,1),(m,n)}$. Fix $0 < s, t < \infty$ and $\gamma > 0$, and for a scaling parameter $N$ let $(m, n)$ satisfy

$$
|m - N s| \le \gamma N^{2/3} \qquad\text{and}\qquad |n - N t| \le \gamma N^{2/3} .
$$

For a height $j$ let $v_0(j)$ and $v_1(j)$ be the leftmost and rightmost points of the path on the horizontal line at height $j$.

**Theorem (Seppäläinen, 2012).** Let $0 < \tau < 1$. There are finite constants $C$, $C_0$ and $N_0$, depending on $s$, $t$, $\mu$, $\gamma$ and $\tau$, such that for all $N \ge N_0$ and $b \ge C_0$,

$$
P_{(1,1),(m,n)}\Big( v_0(\lfloor \tau n \rfloor) < \tau m - b N^{2/3} \ \text{ or } \ v_1(\lfloor \tau n \rfloor) > \tau m + b N^{2/3} \Big) \;\le\; C\, b^{-3},
$$

and the same bound holds for the leftmost and rightmost points on vertical lines, with the roles of the two coordinates exchanged.

The source states the theorem for $0 \le \tau < 1$; paths from $(1,1)$ do not visit height $0$, so the case $\tau = 0$ is left out here. This is the upper half of the [stationary model's](path-fluctuations-of-the-stationary-log-gamma-polymer.md) $N^{2/3}$ path fluctuations, carried over to the model without boundary, with the endpoint in any direction $(s, t)$. The published proof uses a lemma (Lemma 5.4(ii) there, Lemma 5.5(ii) in the revised version) whose proof covered only part of the range of its parameter; the author's corrected version (arXiv:0911.2446v4, Introduction and the proof of its Lemma 5.5(ii)) and the erratum (p. 2057) complete it.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the bulk weights and the polymer measures $Q^\omega_{(1,1),(m,n)}$

## Proof depends on

- [Exit-point bounds for the stationary log-gamma polymer](exit-point-bounds-for-the-stationary-log-gamma-polymer.md): the quenched exit-point tails, applied in a subrectangle of the model with boundary and in the bound on the ratio of the two models' partition functions (the source's (7.5))
- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): the polymer in a subrectangle again has stationary boundary weights

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §2, (2.20)–(2.22) and Theorem 2.5, proved in §7 from (4.34), (6.5) and (7.5); numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), whose Corollary 5.6, Lemma 5.5 and (7.5) are Corollary 5.5, Lemma 5.4 and (7.6) of the published article, [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- T. Seppäläinen, "Erratum to 'Scaling for a one-dimensional directed polymer with boundary conditions'", *The Annals of Probability* 45 (2017), 2056–2058, [doi:10.1214/16-AOP1096](https://doi.org/10.1214/16-AOP1096).
