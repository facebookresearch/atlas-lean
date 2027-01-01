# Stroock-Varadhan support theorem

The topological support of the law of a diffusion with bounded, twice boundedly differentiable coefficients is the closure of the trajectories of the associated control system driven by smooth controls.

**Theorem (Stroock–Varadhan support theorem).** Let $V_0,V_1,\dots,V_m$ be $C^2$ vector fields on $\mathbb R^d$ that are bounded with bounded first and second derivatives, let $B=(B^1,\dots,B^m)$ be a standard Brownian motion and let $X$ be the solution of the Stratonovich equation $dX_t=V_0(X_t)\,dt+\sum_{k=1}^mV_k(X_t)\circ dB^k_t$, $X_0=x$, on $[0,T]$. For $h\in H=\{h:h(t)=\int_0^tu(s)\,ds\text{ for some }u\in L^2([0,T];\mathbb R^m)\}$ (the Cameron–Martin space, absolutely continuous paths with square-integrable derivative $\dot h=u$) let $x^h$ solve $\dot x^h=V_0(x^h)+\sum_kV_k(x^h)\dot h^k$, $x^h(0)=x$. Then the support of the law of $X$ in $C([0,T];\mathbb R^d)$ with the uniform topology is the closure of $\{x^h:h\in H\}$.

## Expansion

For the inclusion of the support in the closure, approximate the Brownian path by its piecewise-linear interpolations on dyadic grids: the corresponding controlled ODE solutions converge to the Stratonovich solution in probability, uniformly on [0, T]. For the reverse inclusion, follow Millet and Sanz-Sole: for a Cameron-Martin path h, use Girsanov's theorem to shift the Brownian motion by h, and show by moment estimates for stochastic integrals (BDG inequalities) that, conditionally on the shifted Brownian motion being uniformly small at the dyadic grid points, the solution stays uniformly close to x^h with positive probability; both steps use only C^2 vector fields bounded with bounded first and second derivatives.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Girsanov–Meyer theorem for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)

## Sources

- A. Millet and M. Sanz-Sole, A simple proof of the support theorem for diffusion processes, Seminaire de Probabilites XXVIII, Lecture Notes in Mathematics 1583, Springer (1994), 36-48, <https://doi.org/10.1007/BFb0073832>.
- P. K. Friz and N. B. Victoir, Multidimensional Stochastic Processes as Rough Paths, Cambridge University Press (2010), Chapter 19, <https://doi.org/10.1017/CBO9780511845079>.
