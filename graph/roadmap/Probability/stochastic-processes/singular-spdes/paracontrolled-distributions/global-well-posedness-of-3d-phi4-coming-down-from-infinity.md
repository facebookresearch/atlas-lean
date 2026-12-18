# Global well-posedness and coming down from infinity for 3D $\Phi^4_3$

The renormalized dynamic $\Phi^4_3$ equation on the three-dimensional torus has an almost-sure global paracontrolled solution, unique in the local solution class, and its norm at every positive time is bounded uniformly over all deterministic initial conditions.

Fix $m\in\mathbb{R}$ and a sufficiently small $\kappa>0$, and write $\mathcal C^\alpha:=B^\alpha_{\infty,\infty}(\mathbb T^3)$. For a smooth approximation $\xi_\delta$ of space-time white noise, set $C_\delta^{(i)}:=c_i^\delta$, where $c_i^\delta$ are the two diverging mass-renormalization constants on the [paracontrolled local well-posedness](paracontrolled-local-well-posedness-of-3d-phi4.md) page, and consider

$$
(\partial_t-\Delta+1)X_\delta
=-X_\delta^3+\bigl(m+1+3C_\delta^{(1)}-9C_\delta^{(2)}\bigr)X_\delta+\xi_\delta.
$$

After moving the $+X_\delta$ term to the right, the finite linear coefficient is $m$. Let $X$ be the maximal paracontrolled solution obtained as the limit in probability of these equations, so that

$$
(\partial_t-\Delta)X=-X^3+mX+\xi.
$$

Its deterministic initial condition is $X_0\in\mathcal C^{-1/2-\kappa}$, and uniqueness is in the paracontrolled solution class constructed on the local well-posedness page.

**Theorem (Mourrat–Weber global existence and coming down from infinity).** Almost surely, simultaneously for every deterministic $X_0\in\mathcal C^{-1/2-\kappa}$, the maximal existence time is infinite. Moreover, for every $p<\infty$,

$$
\sup_{s\ge0}\mathbb{E}\left[
\left(
\sup_{s<t\le s+1}\ \sup_{X_0\in\mathcal C^{-1/2-\kappa}}
\sqrt{t\wedge1}\,\|X(t)\|_{\mathcal C^{-1/2-\kappa}}
\right)^p
\right]<\infty.
$$

## Depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Mourrat–Weber a priori theory for dynamic 3D $\Phi^4_3$](mourrat-weber-a-priori-theory-for-dynamic-3d-phi4.md)

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Theorem 1.1 and equation (1.27), [Springer](https://doi.org/10.1007/s00220-017-2997-4).
