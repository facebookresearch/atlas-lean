# Global well-posedness and coming down from infinity for 3D $\Phi^4_3$

The renormalized dynamic $\Phi^4_3$ equation on the three-dimensional torus has a unique global paracontrolled solution, and its norm at every positive time is bounded uniformly over all deterministic initial conditions.

Let $X$ solve the renormalized stochastic quantization equation

$$
(\partial_t-\Delta)X=-X^3+mX+\xi
$$

on $\mathbb{T}^3$, with deterministic initial condition $X_0\in B^{-1/2-\varepsilon}_{\infty}$, where $\xi$ is space-time white noise, $m\in\mathbb{R}$, and $\varepsilon>0$ is sufficiently small.

**Theorem (Mourrat–Weber global existence and coming down from infinity).** The paracontrolled solution exists uniquely for every time $t\ge0$. Moreover, for every $p<\infty$,

$$
\sup_{s\ge0}\mathbb{E}\left[
\left(
\sup_{s<t\le s+1}\ \sup_{X_0\in B^{-1/2-\varepsilon}_{\infty}}
\sqrt{t\wedge1}\,\|X(t)\|_{B^{-1/2-\varepsilon}_{\infty}}
\right)^p
\right]<\infty.
$$

Consequently the transition semigroup admits an invariant probability measure by the Krylov–Bogoliubov construction.

## Depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Coming-down-from-infinity estimate for the Mourrat–Weber $\Phi^4_3$ split](coming-down-from-infinity-estimate-for-the-mourrat-weber-phi4-split.md)

## Proof depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Coming-down-from-infinity estimate for the Mourrat–Weber $\Phi^4_3$ split](coming-down-from-infinity-estimate-for-the-mourrat-weber-phi4-split.md)

## Remarks

The proof restarts the local solution on successive intervals with the rough component reset to zero. The damped split changes neither $v+w$ nor the final solution, while the coming-down estimate supplies an initial-data-independent bound at every positive time.

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Theorem 1.1 and equation (1.27), [Springer](https://doi.org/10.1007/s00220-017-2997-4).
