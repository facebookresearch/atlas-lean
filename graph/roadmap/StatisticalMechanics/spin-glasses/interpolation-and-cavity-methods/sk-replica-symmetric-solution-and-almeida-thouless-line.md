# SK replica-symmetric solution and Almeida–Thouless instability line

Evaluating the Parisi functional on a constant overlap $q \in [0, 1]$ gives the replica-symmetric (RS) upper bound $\mathrm{RS}(\beta, h)$, which is exact at high temperature ($\beta < 1$ for $h = 0$) and strictly fails below the de Almeida–Thouless instability line.

Let $\beta > 0$, $h \in \mathbb{R}$, and let $z \sim \mathcal{N}(0, 1)$ be a standard Gaussian random variable. Define the *replica-symmetric (RS) functional* on $q \in [0, 1]$ by

$$
\mathcal{P}_{\mathrm{RS}}(\beta, h; q) = \log 2 + \mathbb{E}\Big[\log\cosh\big(h + \beta\sqrt{q}\, z\big)\Big] + \frac{\beta^2}{4}(1 - q)^2,
$$

which equals the $k = 1$ replica-symmetric specialization of the Parisi functional $\mathcal{P}_k(m, q)$, and set $\mathrm{RS}(\beta, h) = \inf_{q} \mathcal{P}_{\mathrm{RS}}(q)$ over $q \in [0, 1]$. Every critical point satisfies the SK self-consistency equation

$$
q = \mathbb{E}\Big[\tanh^2\big(h + \beta\sqrt{q}\, z\big)\Big].
$$

**Theorem (Sherrington–Kirkpatrick, 1975; de Almeida–Thouless, 1978; Toninelli, 2002; Talagrand, 2006).**

1. (Universal RS upper bound.) By Guerra's bound, $F(\beta, h) \le \mathrm{RS}(\beta, h)$ for all $\beta > 0$ and $h \in \mathbb{R}$.

2. (High-temperature exactness.) At $h = 0$, the RS minimizer for $0 < \beta \le 1$ is $q = 0$, and $F(\beta, 0) = \mathrm{RS}(\beta, 0) = \log 2 + \beta^2 / 4$ holds for all $0 < \beta \le 1$; for arbitrary $h \in \mathbb{R}$, $F(\beta, h) = \mathrm{RS}(\beta, h)$ holds throughout the Talagrand high-temperature region $0 < \beta < 1/2$ (Talagrand, Volume I, Theorem 1.4.1).

3. (Almeida–Thouless instability implies strict replica symmetry breaking.) Take $q(\beta, h) = 0$ when $h = 0$ and otherwise let $q(\beta, h) \in (0, 1)$ be the unique positive solution of $q = \mathbb{E}[\tanh^2(h + \beta\sqrt{q}\,z)]$. Whenever $(\beta, h)$ violates the *de Almeida–Thouless (AT) stability condition*,

$$
\beta^2\, \mathbb{E}\Big[\operatorname{sech}^4\big(h + \beta\sqrt{q(\beta, h)}\, z\big)\Big] > 1,
$$

the replica-symmetric formula fails strictly: $F(\beta, h) < \mathrm{RS}(\beta, h)$ (in particular, at $h = 0$, replica symmetry breaks for every $\beta > 1$).

## Depends on

- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): existence of the infinite-volume SK free energy $F(\beta, h)$
- [The Parisi functional](../sherrington-kirkpatrick-model/parisi-functional.md): Parisi functional $\mathcal{P}_k(m, q)$ specialized to $k = 1$
- [Guerra's replica-symmetry-breaking bound for the SK model at every system size](../sherrington-kirkpatrick-model/free-energy-le-parisi-functional.md): Guerra's universal upper bound $F_N \le \mathcal{P}_k(m, q)$

## Proof depends on

- [Guerra's replica-symmetry-breaking bound for the SK model at every system size](../sherrington-kirkpatrick-model/free-energy-le-parisi-functional.md): universal upper bound $F \le \mathrm{RS}$ and strict improvement by 1-RSB perturbation when the AT condition fails
- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): existence of $F(\beta, h)$

## Sources

- D. Sherrington and S. Kirkpatrick, "Solvable model of a spin-glass", *Physical Review Letters* 35 (1975), 1792–1796, [doi:10.1103/PhysRevLett.35.1792](https://doi.org/10.1103/PhysRevLett.35.1792).
- J. R. L. de Almeida and D. J. Thouless, "Stability of the Sherrington–Kirkpatrick solution of a spin glass model", *Journal of Physics A* 11 (1978), 983–990, [doi:10.1088/0305-4470/11/5/028](https://doi.org/10.1088/0305-4470/11/5/028).
- F. L. Toninelli, "About the Almeida–Thouless transition line in the Sherrington–Kirkpatrick mean-field spin glass model", *Europhysics Letters* 60 (2002), 764–767, [doi:10.1209/epl/i2002-00667-5](https://doi.org/10.1209/epl/i2002-00667-5).
- M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Springer, 2011, Chapter 1, §1.3, Theorem 1.4.1, and §1.13, [doi:10.1007/978-3-642-15202-3](https://doi.org/10.1007/978-3-642-15202-3).
