# Guerra–Toninelli superadditivity and existence of the SK free-energy limit

Interpolating an $(N_1 + N_2)$-spin Sherrington–Kirkpatrick system to two decoupled subsystems of sizes $N_1$ and $N_2$ proves superadditivity of $\mathbb{E}\log Z_N$, establishing existence of the infinite-volume SK free-energy limit.

Let $\beta \in \mathbb{R}$, $h \in \mathbb{R}$, and for each integer $N \ge 1$, let $F_N(\beta, h) = N^{-1} \mathbb{E} \log Z_N(\beta, h)$ be the quenched free energy per spin of the Sherrington–Kirkpatrick model (with Hamiltonian $H_N(\sigma)$ and external field $h \sum_i \sigma_i$). Let $\widetilde{H}_N$ be the full-sum Gaussian variant including diagonal terms, whose covariance is

$$
\mathbb{E}\big[\widetilde{H}_N(\sigma^1)\, \widetilde{H}_N(\sigma^2)\big] = \frac{\beta^2 N}{2}\, R_{1,2}^2
$$

and whose free energy $\widetilde{F}_N(\beta, h)$ differs from $F_N(\beta, h)$ only by an $O(1/N)$ shift.

**Theorem (Guerra–Toninelli, 2002).**

1. (Superadditivity.) For all integers $N_1, N_2 \ge 1$ with $N = N_1 + N_2$, interpolating between $\widetilde{H}_N$ and two independent copies $\widetilde{H}_{N_1} + \widetilde{H}_{N_2}$ gives the nonnegative overlap variance derivative

$$
\frac{d}{dt} \mathbb{E}\log Z_N(t) = -\frac{\beta^2 N}{4}\, \mathbb{E}\Big\langle R_{1,2}^2 - \frac{N_1}{N} (R_{1,2}^{(1)})^2 - \frac{N_2}{N} (R_{1,2}^{(2)})^2 \Big\rangle_t \ge 0
$$

by convexity of $x \mapsto x^2$ applied to $R_{1,2} = \frac{N_1}{N} R_{1,2}^{(1)} + \frac{N_2}{N} R_{1,2}^{(2)}$. Therefore,

$$
\mathbb{E}\log \widetilde{Z}_{N_1 + N_2}(\beta, h) \ge \mathbb{E}\log \widetilde{Z}_{N_1}(\beta, h) + \mathbb{E}\log \widetilde{Z}_{N_2}(\beta, h).
$$

2. (Existence of thermodynamic limit.) By Fekete's superadditive lemma and the upper bound $F_N(\beta, h) \le \log(2 \cosh h) + \beta^2 / 4$, the thermodynamic limit exists and is finite for all $\beta, h \in \mathbb{R}$:

$$
F(\beta, h) := \lim_{N \to \infty} F_N(\beta, h) = \sup_{N \ge 1} \widetilde{F}_N(\beta, h).
$$

## Depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian interpolation derivative formula
- [Free energy of the SK model](../sherrington-kirkpatrick-model/free-energy.md): SK quenched free energy $F_N(\beta, h)$
- [Covariance function of the SK model](../sherrington-kirkpatrick-model/sk-covariance.md): quadratic overlap covariance $N \xi(R_{1,2}) = \frac{\beta^2 N}{2} R_{1,2}^2$

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): exact derivative $\varphi'(t)$ for $X = \widetilde{H}_N$ and $Y = \widetilde{H}_{N_1} + \widetilde{H}_{N_2}$
- [Covariance function of the SK model](../sherrington-kirkpatrick-model/sk-covariance.md): convexity of $\xi(x) = \beta^2 x^2 / 2$

## Sources

- F. Guerra and F. L. Toninelli, "The thermodynamic limit in mean field spin glass models", *Communications in Mathematical Physics* 230 (2002), 71–79, Theorem 1 (superadditivity) and Theorem 2 ($\lim_N \alpha_N = \sup_N \alpha_N$), [doi:10.1007/s00220-002-0699-y](https://doi.org/10.1007/s00220-002-0699-y).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Theorem 1.2, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
