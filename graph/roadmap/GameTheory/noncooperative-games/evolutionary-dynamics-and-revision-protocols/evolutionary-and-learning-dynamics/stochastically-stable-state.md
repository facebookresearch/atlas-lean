# Stochastically stable state

A stochastically stable state of a family of perturbed Markov chains is a state that keeps non-negligible long-run probability as the perturbation vanishes; it is the selection criterion behind long-run equilibrium and convention-selection results.

**Setting.** Let $Z$ be a finite state space and $P^0$ a transition matrix on $Z$ (the unperturbed process). A perturbed Markov process is a family $(P^\varepsilon)_{0<\varepsilon\le\bar\varepsilon}$, $\bar\varepsilon>0$, of transition matrices on $Z$ such that each $P^\varepsilon$ is irreducible and aperiodic and $P^\varepsilon_{zz'}\to P^0_{zz'}$ as $\varepsilon\to 0$ for all $z,z'\in Z$. Each $P^\varepsilon$ then has a unique stationary distribution $\mu^\varepsilon$. The family is regular if for every pair $z,z'$ with $P^\varepsilon_{zz'}>0$ for some $\varepsilon$ there is a resistance $r(z,z')\ge 0$ with

$$
0<\lim_{\varepsilon\to 0}\varepsilon^{-r(z,z')}P^\varepsilon_{zz'}<\infty .
$$

**Definition (Foster and Young 1990; Young 1993).** A state $z\in Z$ is stochastically stable if

$$
\liminf_{\varepsilon\to 0}\mu^\varepsilon(z)>0 .
$$

**Conventions.** For a regular perturbed process the limit $\mu^0=\lim_{\varepsilon\to 0}\mu^\varepsilon$ exists and is a stationary distribution of $P^0$, so $z$ is stochastically stable exactly when $\mu^0(z)>0$; stochastically stable states then exist and lie in recurrent classes of $P^0$. A resistance is zero exactly for transitions possible under $P^0$. Foster and Young introduced the notion for continuous-state evolutionary dynamics with vanishing noise; the finite-state form above is Young's.

## Depends on

None.

## Proof depends on

None.

## Sources

- Young, H. P. (1993). The evolution of conventions. Econometrica 61, 57-84. [doi:10.2307/2951778](https://doi.org/10.2307/2951778)
- Foster, D., and Young, P. (1990). Stochastic evolutionary game dynamics. Theoretical Population Biology 38, 219-232. [doi:10.1016/0040-5809(90)90011-j](https://doi.org/10.1016/0040-5809(90)90011-j)
