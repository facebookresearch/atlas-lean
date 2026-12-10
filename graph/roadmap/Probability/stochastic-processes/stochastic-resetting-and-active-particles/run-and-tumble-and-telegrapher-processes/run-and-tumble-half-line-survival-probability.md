# Exact survival probability of a one-dimensional run-and-tumble particle on the half-line

For a 1D run-and-tumble particle on $(0, \infty)$ with an absorbing boundary at $0$, the Laplace transforms of the survival probabilities $Q_\pm(x_0, t)$ are closed-form exponentials in $\mu(s) = \sqrt{s(s + 2\gamma)}$, yielding the Bessel-function survival law $Q_+(0^+, t) = e^{-\gamma t}[I_0(\gamma t) + I_1(\gamma t)]$.

Let $(X_t, \sigma_t)_{t \ge 0}$ be a 1D run-and-tumble particle with speed $v > 0$ and tumble rate $\gamma > 0$ started at $x_0 > 0$ with initial direction $\sigma_0 = \pm 1$, and let

$$
Q_\pm(x_0, t) = \mathbb{P}_{(x_0, \pm 1)}\!\left(\inf_{0 \le u \le t} X_u > 0\right) \qquad (t \ge 0)
$$

be the survival probabilities up to time $t$. Their Laplace transforms $\tilde{q}_\pm(x_0, s) = \int_0^{\infty} e^{-s t} Q_\pm(x_0, t)\,dt$ ($s > 0$) solve the backward system

$$
v\,\partial_x \tilde{q}_+ - (s + \gamma)\tilde{q}_+ + \gamma \tilde{q}_- = -1, \qquad -v\,\partial_x \tilde{q}_- - (s + \gamma)\tilde{q}_- + \gamma \tilde{q}_+ = -1
$$

with absorbing boundary condition $\tilde{q}_-(0^+, s) = 0$ (a particle at $0$ moving left immediately exits) and boundedness as $x_0 \to \infty$. Setting $\mu(s) = \sqrt{s(s + 2\gamma)} > 0$:

**Exact Laplace transforms on $(0, \infty)$.** For every $x_0 > 0$ and $s > 0$,

$$
\tilde{q}_-(x_0, s) = \frac{1}{s}\bigl(1 - e^{-\mu(s) x_0 / v}\bigr), \qquad \tilde{q}_+(x_0, s) = \frac{1}{s}\left(1 - \frac{s + \gamma - \mu(s)}{\gamma}\,e^{-\mu(s) x_0 / v}\right).
$$

**Boundary survival at $x_0 \to 0^+$.** While $Q_-(0^+, t) = 0$ for all $t > 0$, the right-moving transform $\tilde{q}_+(0^+, s) = \frac{\mu(s) - s}{s\,\gamma}$ inverts explicitly in terms of modified Bessel functions of the first kind to

$$
Q_+(0^+, t) = e^{-\gamma t}\bigl[I_0(\gamma t) + I_1(\gamma t)\bigr] \sim \sqrt{\frac{2}{\pi \gamma t}} \qquad (t \to \infty),
$$

exhibiting $t^{-1/2}$ late-time decay while remaining strictly positive at $x_0 = 0^+$.

## Depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)
- [Kac's telegrapher equation and its diffusive scaling limit](kac-telegrapher-equation-and-diffusive-limit.md)

## Proof depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)
- [Kac's telegrapher equation and its diffusive scaling limit](kac-telegrapher-equation-and-diffusive-limit.md)

## Sources

- J. Masoliver, J. M. Porrà, and G. H. Weiss, *Solutions of the telegrapher's equation in the presence of traps*, Phys. Rev. A 45(4) (1992), 2222–2227, [APS](https://doi.org/10.1103/PhysRevA.45.2222).
- G. H. Weiss, *Some applications of persistent random walks and the telegrapher's equation*, Physica A 311(3–4) (2002), 381–410, Section 3, [DOI](https://doi.org/10.1016/S0378-4371(02)00805-1).
- K. Malakar et al., *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 3, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
