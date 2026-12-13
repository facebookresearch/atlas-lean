# Inverse-probability-weighted contrast

For a treatment event $T$, a covariate $X$ and an
observed outcome $Y$, let $e(x) = \mu(T \cap \{X = x\})/\mu\{X = x\}$ be the cell ratio, taken to be
$0$ when $\mu\{X = x\} = 0$ and equal to $P(T \mid X = x)$ when $0 < \mu\{X = x\} < \infty$.
The inverse-probability-weighted contrast is
$\mathbb{E}\big[\mathbf 1_TY/e(X) - \mathbf 1_{T^c}Y/(1 - e(X))\big]$ (the Bochner integral, $0$
when the integrand is not integrable). Quotients with $e(X) = 0$ or $1 - e(X) = 0$ are read as $0$.

## Sources

- The left-hand side of the IPW identification of the average treatment effect (Horvitz & Thompson 1952; Rosenbaum 1987).
