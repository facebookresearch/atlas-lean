# Pressure work and surface work in the energy flux of a capillary wave

Let two inviscid, incompressible fluids of constant densities $\rho_->0$ and $\rho_+>0$ occupy the half-planes $D_-=\{y<0\}$ and $D_+=\{y>0\}$ in the reference state, with $x\in\mathbb R$ along their interface. Linearise about rest, with irrotational motion, no gravity and constant interfacial tension $\gamma>0$.

For $k>0$ put $\omega=\omega(k)=\sqrt{\gamma k^3/(\rho_-+\rho_+)}$, $c=\omega/k$ and $\psi=kx-\omega t$ at time $t\in\mathbb R$. Take the travelling mode of amplitude $a>0$ with interface displacement $\eta$ and potentials $\phi_\pm$ given by

$$
\eta=a\cos\psi,\qquad
\phi_-=-ac e^{ky}\sin\psi,\qquad \phi_+=ac e^{-ky}\sin\psi.
$$

The velocities $-\nabla\phi_\pm$ decay away from the interface, with $\nabla$ acting on $(x,y)$. Write $p_\pm=\rho_\pm\partial_t\phi_\pm$ for the pressure perturbations. The interface conditions at $y=0$ are $\eta_t=-\partial_y\phi_-=-\partial_y\phi_+$ and $p_--p_+=-\gamma\eta_{xx}$.

At fixed $x$ average over $0\le t\le 2\pi/\omega$, writing this mean as $\langle\cdot\rangle$. Let $I_-=(-\infty,0)$ and $I_+=(0,\infty)$. Write $E$ for the mean wave energy per horizontal area, and $F_p,F_\gamma$ for the mean rightward power per unit transverse width from pressure and tension respectively:

$$
\begin{aligned}
E&=\left\langle\sum_{j\in\{-,+\}}\frac{\rho_j}{2}\int_{I_j}|\nabla\phi_j|^2\,dy+\frac{\gamma}{2}\eta_x^2\right\rangle,\\
F_p&=\left\langle\sum_{j\in\{-,+\}}\int_{I_j}p_j(-\partial_x\phi_j)\,dy\right\rangle,\qquad
F_\gamma=\left\langle-\gamma\eta_x\eta_t\right\rangle.
\end{aligned}
$$

Then the combined flux gives the group velocity:

$$
\begin{aligned}
E&=\tfrac12\gamma k^2a^2,\qquad F_p=\tfrac12 cE,\\
F_\gamma&=\left\langle\gamma k^2 ca^2\sin^2\psi\right\rangle=cE,\\
F_p+F_\gamma&=\omega'(k)E=\tfrac32 cE.
\end{aligned}
$$

## Depends on

- [Group velocity of a narrow-band wave packet](group-velocity-of-a-wave-packet.md)
- [Mean over one period](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/period-mean.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Exponential moments](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-integral/integral-exp-neg-mul-pow-ioi.md) for the zeroth moment.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 266, (1)–(6), pp. 456–457 (linear model), (7)–(12), (14)–(16), p. 457 (energies and travelling mode), (17)–(21) and the comparison following (21), p. 458 (energy flux and group velocity). The signs $-,+$ distinguish the fluids below and above $y=0$. Here $\gamma=T_1$ and $\omega=\sigma$; the potentials use the rightward combination of (1)–(3) for (18). For rightward tension work we insert a minus sign before the derivative product printed above (21). For (18) this agrees with Lamb's positive squared-sine expression and the mean in (21).
