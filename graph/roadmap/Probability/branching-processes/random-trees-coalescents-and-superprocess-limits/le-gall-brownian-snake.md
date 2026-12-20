# Le Gall's Brownian snake construction of super-Brownian motion

The Brownian snake, a path-valued Markov process driven by reflected Brownian motion, gives a pathwise construction of super-Brownian motion with its genealogy.

**Theorem (Le Gall's Brownian snake).** Let $\zeta$ be reflected Brownian motion on $[0,\infty)$ started at $0$. The Brownian snake in $\mathbb R^d$ started at $x$ is the Markov process $(W_s)_{s\ge0}$ with values in stopped paths $w:[0,\zeta_w]\to\mathbb R^d$, $w(0)=x$, whose lifetime process $\zeta_{W_s}$ equals $\zeta_s$ and whose transition from $W_s$ to $W_{s'}$ keeps $W_s$ on $[0,\min_{[s,s']}\zeta]$ and extends it afterwards by an independent Brownian path up to lifetime $\zeta_{s'}$. For $t>0$ let $\ell^t_s=\lim_{\varepsilon\downarrow0}\varepsilon^{-1}\int_0^s\mathbf 1\{t\le\zeta_u<t+\varepsilon\}\,du$ be the occupation-density local time of $\zeta$ at level $t$ up to time $s$, let $\ell^0_s=\lim_{t\downarrow0}\ell^t_s$ be its continuous extension to level $0$ (twice the boundary regulator of the reflection), and let $\tau_r=\inf\{s:\ell^0_s>r\}$. Then for every $r>0$ the measure-valued process

$$X_t(A)=\int_0^{\tau_r}\mathbf 1_A\bigl(W_s(\zeta_s)\bigr)\,d_s\ell^t_s\qquad(t\ge0,\ A\subseteq\mathbb R^d\text{ Borel})$$

is a super-Brownian motion with quadratic branching mechanism $\psi(u)=2u^2$ started at $r\delta_x$.

## Expansion

Construct the snake via its transition kernels and check the Markov property using the Markov property of reflected Brownian motion and independence of the Brownian extensions. Use Ito's excursion theory to decompose the snake into excursions of the lifetime process indexed by local time at zero, forming a Poisson point process. Compute the Laplace functional of the occupation measures through the excursion measure and show it solves the semilinear equation with mechanism 2u^2, identifying super-Brownian motion.

## Depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ito-excursion-theorem-poisson-point-process.md)
- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)

## Proof depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ito-excursion-theorem-poisson-point-process.md)
- [Second Ray–Knight theorem for Brownian local time at inverse local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ray-knight-second-theorem.md)
- [Super-Brownian motion as the scaling limit of branching Brownian particle systems](super-brownian-motion-scaling-limit.md)

## Sources

- J.-F. Le Gall, A class of path-valued Markov processes and its applications to superprocesses, Probability Theory and Related Fields 95 (1993), 25-46, <https://doi.org/10.1007/BF01197336>.
- J.-F. Le Gall, Spatial Branching Processes, Random Snakes and Partial Differential Equations, Birkhauser (1999), Chapter IV, <https://doi.org/10.1007/978-3-0348-8683-3>.
