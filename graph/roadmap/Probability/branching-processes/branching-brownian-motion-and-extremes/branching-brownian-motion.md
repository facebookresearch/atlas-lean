# One-dimensional binary branching Brownian motion

Standard one-dimensional binary branching Brownian motion (BBM) evolves a population of particles that independently perform standard Brownian motion and split into two offspring at rate $1$, generating a hierarchically correlated Gaussian field indexed by the branching tree.

Start at time $t = 0$ with a single root particle at position $0 \in \mathbb{R}$. Each active particle $u$ moves according to an independent standard real Brownian motion (variance $1$ per unit time) and carries an independent exponential lifetime of rate $1$. At the end of its lifetime, particle $u$ dies and is replaced at its terminal location by two offspring particles $u1$ and $u2$ (labelled in Ulam–Harris tree notation), which thereafter evolve independently by the same law.

For each $t \ge 0$, let $\mathcal{N}(t)$ denote the finite set of particles alive at time $t$, and for $u \in \mathcal{N}(t)$ let $X_u(t) \in \mathbb{R}$ denote its position at time $t$. The **maximum of branching Brownian motion** at time $t$ is

$$
M_t = \max_{u \in \mathcal{N}(t)} X_u(t).
$$

## Remarks

The population size $|\mathcal{N}(t)|$ follows a Yule process with $\mathbb{E}[|\mathcal{N}(t)|] = e^t$. Conditioned on the branching tree up to time $t$, $(X_u(t))_{u \in \mathcal{N}(t)}$ is a centered Gaussian vector with covariance $\operatorname{Cov}(X_u(t), X_v(t)) = d(u, v)$, where $d(u, v) \in [0, t]$ is the split time of the most recent common ancestor of $u$ and $v$.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Sources

- H. P. McKean, *Application of Brownian motion to the equation of Kolmogorov–Petrovskii–Piskunov*, Comm. Pure Appl. Math. 28(3) (1975), 323–331, [Wiley](https://doi.org/10.1002/cpa.3160280302).
- A. Bovier, *Gaussian Processes on Trees: From Spin Glasses to Branching Brownian Motion*, Cambridge Studies in Advanced Mathematics 163, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
