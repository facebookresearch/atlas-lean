# Brownian loop measure and Brownian loop soup

The planar Brownian loop measure $\mu_D^{\mathrm{loop}}$ integrates killed Brownian bridge laws over duration $t > 0$ and root $z \in D$ against $t^{-1} p_t^D(z, z)\,dt\,dz$ modulo root forgetting, and the Brownian loop soup $\mathcal{L}_D^\alpha$ of intensity parameter $\alpha > 0$ (central charge $c = 2\alpha$) is the Poisson point process with intensity $\alpha\,\mu_D^{\mathrm{loop}}$.

Let $D \subseteq \mathbb{C}$ be a nonempty planar domain. A **rooted continuous loop** in $D$ is a continuous path $\gamma : [0, t_\gamma] \to D$ of finite duration $t_\gamma \in (0, \infty)$ with $\gamma(0) = \gamma(t_\gamma)$. For $z \in D$ and $t > 0$, let $p_t^D(z, z)$ denote the transition density at $(z, z)$ of standard planar Brownian motion killed upon exiting $D$ (so $p_t^{\mathbb{C}}(z, z) = (2\pi t)^{-1}$), and let $\mathbb{P}_{z \to z; t}^D$ denote the normalized probability law of a planar Brownian bridge from $z$ to $z$ of duration $t$ conditioned to remain inside $D$.

1. **Rooted and unrooted Brownian loop measure:** The **rooted Brownian loop measure** on $D$ is the $\sigma$-finite measure

$$
\mu_D^{\mathrm{rooted}}(d\gamma) := \int_D \int_0^\infty \frac{1}{t}\, p_t^D(z, z)\, \mathbb{P}_{z \to z; t}^D(d\gamma)\, dt\, dz.
$$

Identifying rooted loops modulo cyclic time shift $\gamma(\cdot) \sim \gamma(\cdot + s \bmod t_\gamma)$ ($s \in [0, t_\gamma)$) yields the space of **unrooted continuous loops** in $D$. The pushforward of $\mu_D^{\mathrm{rooted}}$ under the root-forgetting quotient map is the **Brownian loop measure** $\mu_D^{\mathrm{loop}}$ on $D$.

2. **Brownian loop soup:** For any intensity parameter $\alpha > 0$, the **Brownian loop soup** $\mathcal{L}_D^\alpha$ on $D$ is the Poisson point process on the space of unrooted continuous loops in $D$ with intensity measure $\alpha\,\mu_D^{\mathrm{loop}}$. Following Lupu (Section 1, equations (1.1)–(1.2)), this intensity parameter is paired with the **central charge** $c := 2\alpha$, so that a loop soup of central charge $c > 0$ has intensity $\frac{c}{2}\,\mu_D^{\mathrm{loop}}$ (with $\alpha = 1/2$ corresponding to $c = 1$).

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Counting measure of a point process](../../point-processes/poisson-point-processes/counting-measure.md)

## Proof depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Counting measure of a point process](../../point-processes/poisson-point-processes/counting-measure.md)

## Sources

- G. F. Lawler and W. Werner, *The Brownian loop soup*, Probab. Theory Related Fields 128 (2004), 565–588, [Springer](https://doi.org/10.1007/s00440-003-0319-6), Sections 2–3.
- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. (2) 176 (2012), 1827–1917, [Annals of Mathematics](https://doi.org/10.4007/annals.2012.176.3.8), Section 2.2.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. (JEMS) 21 (2019), 1201–1227, [EMS Press](https://doi.org/10.4171/JEMS/859), Section 1 (Equation (1.1) and the normalization $c = 2\alpha$).
