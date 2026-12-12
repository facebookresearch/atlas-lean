# Which of three half-line beam boundary conditions conserve energy?

For a real solution of $u_{tt}+Ku_{xxxx}=0$ on $x>0$, $K>0$, let

$$
E(t)=\frac12\int_0^\infty (u_t^2+Ku_{xx}^2)\,dx.
$$

Suppose $u$ is smooth up to $x=0$ and its derivatives decay rapidly at infinity, locally uniformly in time. Then $E^{\prime}(t)=K(u_tu_{xxx}-u_{xt}u_{xx})(0,t)$. A clamp $u=u_x=0$ for all $t$ conserves $E$. Neither $u=u_{xxx}=0$ nor $u_x=u_{xx}=0$ alone guarantees conservation: the first pair admits a finite-energy solution with $E^{\prime}(0)>0$, the second one with $E^{\prime}(0)<0$.

## Depends on

- [Beam Mode Energy](beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-energy.md): the kinetic and bending terms here use unit mass density and bending stiffness $K$; the integral is over the half-line rather than one interval mode.
- [Is Clamped Free](beam-modes-simply-supported-mode-and-clamped-fre/is-clamped-free.md): the clamp imposes both displacement and slope, not displacement and third derivative.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): multiply the equation by $u_t$ and use the product rule to obtain $\partial_t[(u_t^2+Ku_{xx}^2)/2]=K\partial_x(u_{xt}u_{xx}-u_tu_{xxx})$. Integrate in $x$ and use decay at infinity. At a clamp both $u_t$ and $u_{xt}$ vanish, giving the conservation assertion.
- [Mode Family iterated Deriv four](beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md): for $\varepsilon=\pm1$ set $X_\varepsilon(z)=\cos z+\sin z+\varepsilon e^{-z}$, so $X_\varepsilon^{(4)}=X_\varepsilon$. At zero the traces through order three are $(0,2,-2,0)$ for the minus sign and $(2,0,0,-2)$ for the plus sign. With $\omega=\sqrt K\,k^2$, each $X_\varepsilon(kx)(\cos(\omega t)+\sin(\omega t))$ solves the PDE and satisfies its corresponding pair of traces for every $t$.
- [Non-stationary phase estimate](../../../Analysis/distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md): choose a nonzero nonnegative $a\in C_c^\infty((1,2))$ and integrate these separated solutions against $a(k)\,dk$. This packet, unlike an individual oscillating mode, has finite energy: repeated integration by parts in $k$ on the trigonometric pieces yields any power of spatial decay, and the decaying exponential piece is $O(e^{-x})$. Spatial and time derivatives only change the smooth amplitude, with uniform estimates on compact time intervals. Thus one may differentiate under the integral, and the trace pairs persist. Write $m_j=\int a(k)k^j\,dk>0$. At $t=0$ the minus packet has $u_{xt}=2\sqrt K\,m_3$, $u_{xx}=-2m_2$, while the plus packet has $u_t=2\sqrt K\,m_2$, $u_{xxx}=-2m_3$. The flux formula gives $+4K^{3/2}m_2m_3$ and $-4K^{3/2}m_2m_3$ respectively.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=100), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Conservation for the three listed trace pairs is posed as an exercise in the Problems to §2.7, Problem 2, printed p. 90. The flux identity verifies the clamped pair; the two explicit wave packets correct the assertion for the other pairs as printed.
