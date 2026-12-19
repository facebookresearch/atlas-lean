# Doppler shift of a dispersion relation in a uniform stream

Let a homogeneous fluid move with constant velocity $\mathbf U\in\mathbb R^3$ relative to a laboratory. Use Galilean coordinates: the event at position $\mathbf x\in\mathbb R^3$ and time $t\in\mathbb R$ in the laboratory has fluid coordinates $\mathbf x'=\mathbf x-\mathbf U t$, $t'=t$.

Fix a plane wave with wavevector $\mathbf k\in\mathbb R^3\setminus\{0\}$. On its chosen dispersion branch let $\Omega_0(\mathbf k)\in\mathbb R$ be its angular frequency in the fluid frame. Assume phase invariance between the frames, with fluid-frame phase

$$
\theta'(\mathbf x',t')=\mathbf k\cdot\mathbf x'-\Omega_0(\mathbf k)t'.
$$

Then the laboratory phase $\theta(\mathbf x,t)=\theta'(\mathbf x-\mathbf U t,t)$ has the same wavevector and the shifted dispersion relation

$$
\nabla_{\mathbf x}\theta=\mathbf k,\qquad
\omega=-\partial_t\theta=\Omega_0(\mathbf k)+\mathbf U\cdot\mathbf k,
$$

where $\omega$ is the signed angular frequency at a fixed laboratory position.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://arxiv.org/pdf/1604.03835v1#page=10), lecture notes, 13 April 2016, §3.1.1, (3.1)–(3.3), p. 10. Use the coordinate and derivative transformations with boost velocity $\mathbf U$.
- G. M. Webb, G. P. Zank, E. Kh. Kaghashvili and R. E. Ratkiewicz, [*Magnetohydrodynamic waves in non-uniform flows I: a variational approach*](https://escholarship.org/uc/item/7cq769xr), Journal of Plasma Physics **71** (2005), 785–809, §4, (4.17) and the following lines, p. 795. Only the phase kinematics are used: take a constant flow and an affine phase, and write their fluid frequency $\omega'$ as $\Omega_0(\mathbf k)$. No particular magnetohydrodynamic dispersion branch is assumed.
