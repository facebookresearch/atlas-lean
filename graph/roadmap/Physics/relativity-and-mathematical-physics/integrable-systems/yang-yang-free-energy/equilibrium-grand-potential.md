# Minimum grand potential per length

Let $c,T>0$ and $\mu\in\mathbb R$. For the repulsive gas in units $\hbar=2m=k_{\mathrm B}=1$, let $\varepsilon$ solve the Yang–Yang equation with $\varepsilon(k)-k^2$ bounded. The minimum of the continuum Yang–Yang functional per length is

$$
\min_{\rho,\rho_h}\mathcal G(\rho,\rho_h)
=-\frac{T}{2\pi}\int_{\mathbb R}\log\!\left(1+e^{-\varepsilon(k)/T}\right)\,dk.
$$

The minimum is over nonnegative particle and hole densities satisfying the Bethe constraint with finite particle, energy and entropy densities. The particle density is not fixed in this minimization.

## Depends on

- [Grand potential functional of the Bethe densities](free-energy-functional.md)
- [Particle and hole density constraint](particle-and-hole-densities.md)
- [Real dressed energy of the repulsive gas](../yang-yang-iteration/real-dressed-energy.md)

## Proof depends on

- [Equilibrium ratio of holes to particles](equilibrium-ratio.md)

## Expansion

Starting with the independent dressed energy, solve for the total density using the filling $1/(1+e^{\varepsilon/T})$. Show that the solution gives an admissible pair attaining the lower bound in the equilibrium ratio criterion. This is a variational problem over densities, not a limit of finite-ring traces.

## Sources

- M. Takahashi, [*Thermodynamical Bethe Ansatz and Condensed Matter*](https://arxiv.org/pdf/cond-mat/9708087v1), lecture notes, arXiv:cond-mat/9708087v1 (1997), part 2, §3, minimization before (13), (15)–(17) and (20)–(23).
- J.-S. Caux, [*The Bethe Ansatz*](https://integrability.org/e_l_YY.html), notes dated 29 August 2026, Gibbs weight after (l.zl) and (l.g)–(l.e).
