# Fokker–Planck detailed balance, zero probability flux, and reversibility

For an Itô diffusion $dX_t = b(X_t)\,dt + \sqrt{2D}\,dW_t$ ($D > 0$) with positive smooth invariant density $\rho_{\mathrm{eq}}$, detailed balance (self-adjointness of the generator in $L^2(\rho_{\mathrm{eq}})$) is equivalent to vanishing probability flux $J_{\mathrm{eq}} = 0$ and gradient drift $b = D \nabla \log \rho_{\mathrm{eq}}$.

Let $d \ge 1$, $D > 0$, let $b \in C^1(\mathbb{R}^d; \mathbb{R}^d)$ be a drift field generating a non-explosive diffusion $dX_t = b(X_t)\, dt + \sqrt{2D}\, dW_t$ with backward generator $\mathcal{L} f = b \cdot \nabla f + D \Delta f$, and let $\rho_{\mathrm{eq}} \in C^2(\mathbb{R}^d; (0, \infty))$ be a smooth strictly positive probability density ($\int \rho_{\mathrm{eq}} = 1$) that is stationary for the Fokker–Planck operator: $\mathcal{L}^* \rho_{\mathrm{eq}} = -\nabla \cdot J_{\mathrm{eq}} = 0$, where $J_{\mathrm{eq}} = b\rho_{\mathrm{eq}} - D\nabla\rho_{\mathrm{eq}}$ is the stationary probability current.

**Theorem.** The following conditions are equivalent:

1. (*Detailed balance / $L^2$-reversibility*.) The generator $\mathcal{L}$ is symmetric in $L^2(\mathbb{R}^d, \rho_{\mathrm{eq}}\,dx)$ on $C_c^\infty(\mathbb{R}^d)$:

$$
\int_{\mathbb{R}^d} f\, (\mathcal{L} g)\, \rho_{\mathrm{eq}}\, dx = \int_{\mathbb{R}^d} (\mathcal{L} f)\, g\, \rho_{\mathrm{eq}}\, dx
\qquad \text{for all } f, g \in C_c^\infty(\mathbb{R}^d),
$$

equivalently the stationary path law on $[0, T]$ is invariant under time reversal $t \mapsto T - t$.

2. (*Zero equilibrium probability flux*.) $J_{\mathrm{eq}}(x) = 0$ for all $x \in \mathbb{R}^d$.

3. (*Gradient drift / Gibbs form*.) There exist $\beta > 0$ and a potential $U \in C^2(\mathbb{R}^d)$ such that $b = -D \beta \nabla U$ and $\rho_{\mathrm{eq}} = Z^{-1} e^{-\beta U}$ (i.e. $b = D \nabla \log \rho_{\mathrm{eq}}$).

When detailed balance holds, the relative free energy $F(\rho) = \int \rho \log(\rho / \rho_{\mathrm{eq}})\, dx$ decays monotonically along Fokker–Planck solutions at rate $-D \int \rho |\nabla \log(\rho / \rho_{\mathrm{eq}})|^2\, dx \le 0$. By contrast, adding a rotational drift $b_{\mathrm{rot}}$ satisfying $\nabla \cdot (b_{\mathrm{rot}} \rho_{\mathrm{eq}}) = 0$ (so the weighted flux $b_{\mathrm{rot}} \rho_{\mathrm{eq}}$ is divergence-free) preserves $\rho_{\mathrm{eq}}$ ([rotational drifts share the Gibbs stationary density](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence-flux-rotational-gibbs.md)) as a *nonequilibrium steady state* with nonzero circulating current $J_{\mathrm{eq}} = b_{\mathrm{rot}} \rho_{\mathrm{eq}} \neq 0$ ([an explicit rotational drift with nonzero flux](../../../Probability/stochastic-calculus/fokker-planck-equation/exists-rotational-flux-ne-zero.md)).

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md): the driving Brownian motion
- [Itô integral process](../../../Probability/stochastic-calculus/it-integral/ito-integral-2.md): the stochastic integral in the diffusion
- [The Gibbs density is stationary](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md): stationarity of the Gibbs density under gradient-drift Fokker–Planck
- [The Gibbs density has zero flux](../../../Probability/stochastic-calculus/fokker-planck-equation/flux-gibbs-eq-zero.md): vanishing probability flux of the Gibbs density
- [Free-energy decay](../../../Probability/stochastic-calculus/fokker-planck-equation/antitone-on-free-energy.md): free-energy decay along no-flux Fokker–Planck solutions
- [Probability flux of a diffusion](../../../Probability/stochastic-calculus/fokker-planck-equation/flux.md)
- [Fokker–Planck operator](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op.md)
- [Rotational drifts share the Gibbs stationary density](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence-flux-rotational-gibbs.md)
- [An explicit rotational drift with nonzero flux](../../../Probability/stochastic-calculus/fokker-planck-equation/exists-rotational-flux-ne-zero.md)

## Proof depends on

- [The Gibbs density is stationary](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md): Fokker–Planck operator and adjoint identity
- [The Gibbs density has zero flux](../../../Probability/stochastic-calculus/fokker-planck-equation/flux-gibbs-eq-zero.md): integration by parts equating the antisymmetric part of $\mathcal{L}$ to $2 J_{\mathrm{eq}} \cdot \nabla$
- [Free-energy decay](../../../Probability/stochastic-calculus/fokker-planck-equation/antitone-on-free-energy.md): free-energy dissipation identity

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014, Chapter 4, Proposition 4.6 and §4.6, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7).
- H. Risken, *The Fokker–Planck Equation*, 2nd ed., Springer, 1996, Chapter 6, §6.4, [doi:10.1007/978-3-642-61544-3](https://doi.org/10.1007/978-3-642-61544-3).
