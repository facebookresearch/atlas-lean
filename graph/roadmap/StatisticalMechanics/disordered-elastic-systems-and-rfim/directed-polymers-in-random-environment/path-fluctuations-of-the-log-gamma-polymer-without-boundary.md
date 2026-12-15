# Path fluctuations of the log-gamma polymer without boundary

For the log-gamma polymer with i.i.d. bulk weights only and a fixed endpoint, the transversal fluctuations of the path are at most of order $N^{2/3}$.

Fix $\mu > 0$ and take the [log-gamma polymer](log-gamma-polymer-with-boundary-weights.md) without boundary: weights $\{Y_{i,j} : i, j \in \mathbb{N}\}$ i.i.d. with $Y_{i,j}^{-1} \sim \operatorname{Gamma}(\mu, 1)$, quenched polymer measures $Q^\omega_{(1,1),(m,n)}$ on the up-right paths $x = (x_k)$ from $(1,1)$ to $(m,n)$, and annealed measures $P_{(1,1),(m,n)} = \mathbb{E}\, Q^\omega_{(1,1),(m,n)}$. Fix $0 < s, t < \infty$ and $\gamma > 0$, and for a scaling parameter $N$ let $(m, n)$ satisfy

$$
|m - N s| \le \gamma N^{2/3} \qquad\text{and}\qquad |n - N t| \le \gamma N^{2/3} .
$$

For a height $j$ let $v_0(j)$ and $v_1(j)$ be the leftmost and rightmost points of the path on the horizontal line at height $j$.

**Theorem (Seppäläinen, 2012).** Let $0 \le \tau < 1$. There are finite constants $C$, $C_0$ and $N_0$, depending on $s$, $t$, $\mu$, $\gamma$ and $\tau$, such that for all $N \ge N_0$ and $b \ge C_0$,

$$
P_{(1,1),(m,n)}\Big( v_0(\lfloor \tau n \rfloor) < \tau m - b N^{2/3} \ \text{ or } \ v_1(\lfloor \tau n \rfloor) > \tau m + b N^{2/3} \Big) \;\le\; C\, b^{-3},
$$

and the same bound holds for the leftmost and rightmost points on vertical lines, with the roles of the two coordinates exchanged.

This is the upper half of the [stationary model's](path-fluctuations-of-the-stationary-log-gamma-polymer.md) $N^{2/3}$ path fluctuations, carried over to the model without boundary. Here the endpoint may be in any direction $(s, t)$.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the bulk weights and the polymer measures $Q^\omega_{(1,1),(m,n)}$

## Proof depends on

- [Path fluctuations of the stationary log-gamma polymer](path-fluctuations-of-the-stationary-log-gamma-polymer.md): the bounds for the model with boundary, to which the model without boundary is compared

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §2, (2.20)–(2.22) and Theorem 2.5, proved in §7; numbering as in the revised version arXiv:0911.2446v4, [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
