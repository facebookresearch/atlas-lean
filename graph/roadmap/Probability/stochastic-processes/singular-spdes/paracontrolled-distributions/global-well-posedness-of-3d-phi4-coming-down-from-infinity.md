# Global well-posedness and coming down from infinity for 3D $\Phi^4_3$

Despite the two diverging mass renormalizations in 3D $\Phi^4_3$, the defocusing cubic nonlinearity controls the paracontrolled remainder globally in time and forces solutions to come down from infinity uniformly over arbitrary initial data.

Let $\kappa > 0$ be sufficiently small, let $\phi_0 \in \mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)$ be any deterministic initial datum, and let $\phi = Z - Z^{(3)} + u$, where $(\partial_t - \Delta) Z^{(3)} = Z^{:\!3\!:}$, be the maximal Catellier–Chouk paracontrolled solution of the renormalized 3D $\Phi^4_3$ equation on $\mathbb{T}^3$.

**Theorem (Mourrat–Weber global well-posedness and coming down from infinity for $\Phi^4_3$).**

1. *(Global existence.)* Almost surely, the maximal existence time satisfies $T^* = +\infty$, so the paracontrolled solution $\phi$ exists uniquely on $[0, \infty)$ for every initial condition $\phi_0 \in \mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)$.
2. *(Coming down from infinity.)* For every $t_0 > 0$ and every $T > t_0$, there exists a finite random constant $C(t_0, T, \kappa, \mathbb{Z})$ measurable with respect to the enhanced 3D noise $\mathbb{Z}$ and **independent of the initial condition $\phi_0$** such that

$$
\sup_{t \in [t_0, T]} \|u(t)\|_{L^2(\mathbb{T}^3)} + \sup_{t \in [t_0, T]} \|\phi(t)\|_{\mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)} \le C(t_0, T, \kappa, \mathbb{Z}).
$$

In particular, the transition semigroup on $\mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)$ is tight uniformly in the initial condition, yielding existence of a stationary $\Phi^4_3$ measure on $\mathbb{T}^3$.

## Depends on

- [Local paracontrolled fixed point for the 3D cubic equation](phi4-3-local-solution/local-fixed-point.md) (the local controlled solution construction)

## Proof depends on

- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md) (Mourrat–Weber, Appendix A, Proposition A.7)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md) (Mourrat–Weber, Appendix A, Proposition A.13)

## Expansion

Record the local construction needed at a restart for Mourrat–Weber's equation (1.1), including the full periodic white noise, the mass parameter $m$, and the diagrams built using $\partial_t-\Delta+1$ to obtain (1.25)–(1.26). Use Theorem 1.1 and the restart discussion on pp. 682–683 for the $(v,w)$ system with the new initial data; the massless nonzero-mode approximation theorem does not supply this input.

Decompose Mourrat–Weber's global 3D $\Phi^4_3$ a priori estimate into four concrete steps:
1. **High-frequency / low-frequency localized paracontrolled decomposition:** introduce a frequency cutoff $L$ adapted to the solution size so that $u = u_< + u_\ge$ separates small-norm high-frequency paracontrolled modes from large-amplitude low-frequency modes (Mourrat–Weber 2017, Section 3).
2. **Energy testing and absorption of the singular $u :\!Z^2\!:$ term:** test the equation for $u^\#$ against $u$ in $L^2(\mathbb{T}^3)$, using the cubic damping $-\int u^4$ and the parabolic gradient $-\int |\nabla u|^2$ together with interpolation and Young's inequality to absorb every stochastic diagram (Sections 4–6).
3. **Superlinear differential inequality:** deduce $\partial_t \|u(t)\|_{L^2}^2 + c \|u(t)\|_{L^2}^{2 + \theta} \le C(\mathbb{Z})$ (for $\theta > 0$) on intervals where $\|u\|$ is large, giving an initial-data-independent bound at $t = t_0 > 0$ (Section 7).
4. **Bootstrap to local-well-posedness norm:** combine the $L^2$ a priori bound with local paracontrolled regularity to rule out finite-time blow-up in $\mathcal{C}^{-1/2 - \kappa}(\mathbb{T}^3)$ (Section 8).

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, equation (1.1), p. 673, Theorem 1.1 and the modified linear equation and restart discussion, pp. 682–683, §7, and Appendix A, [Springer](https://doi.org/10.1007/s00220-017-2997-4).
