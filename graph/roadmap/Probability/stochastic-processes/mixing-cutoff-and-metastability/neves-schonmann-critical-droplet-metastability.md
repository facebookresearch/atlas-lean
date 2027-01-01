# Neves-Schonmann critical droplet theorem for low-temperature Ising dynamics

At very low temperature, the two-dimensional Ising model in a small positive field escapes from the minus phase through a critical droplet of computable size and energy.

**Theorem (Neves–Schonmann).** Consider the Ising model on a two-dimensional torus $\Lambda\subset\mathbb Z^2$ with coupling $J>0$ and external field $h\in(0,2J)$ such that $2J/h\notin\mathbb Z$, with Hamiltonian $H(\sigma)=-\tfrac J2\sum_{\{x,y\}}\sigma_x\sigma_y-\tfrac h2\sum_x\sigma_x$, the first sum running over unordered nearest-neighbour pairs (each bond counted once, so each disagreeing bond costs $J$), and single-spin-flip Metropolis dynamics at inverse temperature $\beta$, flipping the spin at $x$ at rate $\exp(-\beta[H(\sigma^x)-H(\sigma)]^+)$, started from the all-minus configuration $\boldsymbol{-}$. Let $\ell_c=\lceil 2J/h\rceil$ and

$$\Gamma=4J\ell_c-h\bigl(\ell_c^2-\ell_c+1\bigr).$$

If $\Lambda$ is large enough (depending on $J,h$), then the hitting time $\tau$ of the all-plus configuration satisfies $\lim_{\beta\to\infty}\Pr_{\boldsymbol{-}}\bigl(e^{\beta(\Gamma-\delta)}<\tau<e^{\beta(\Gamma+\delta)}\bigr)=1$ for every $\delta>0$, and with probability tending to one the trajectory passes, before $\tau$, through a configuration consisting of an $(\ell_c-1)\times\ell_c$ rectangle of plus spins with a single protuberance attached to a longer side.

## Expansion

Set up the energy landscape of the finite Ising model and define communication heights and the minimal saddle between the minus and plus configurations. Solve the discrete isoperimetric problem for plus clusters, showing that rectangles shrink when a side is shorter than the critical length and grow otherwise. Compute the energy barrier Gamma as the energy of the critical droplet relative to all-minus, with unordered bond counting. Translate the landscape into hitting-time asymptotics with the low-temperature large-deviation theory of finite-state Metropolis chains, using the strong Markov property at successive visits to stable configurations.

## Depends on

- [Finite-volume Ising Gibbs probability mass function](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-pmf.md)

## Proof depends on

- [Finite-volume Ising Gibbs probability mass function](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-pmf.md)
- [Strong Markov property for everywhere-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain.md)

## Sources

- E. J. Neves and R. H. Schonmann, Critical droplets and metastability for a Glauber dynamics at very low temperatures, Communications in Mathematical Physics 137 (1991), 209-230, <https://doi.org/10.1007/BF02431878>.
