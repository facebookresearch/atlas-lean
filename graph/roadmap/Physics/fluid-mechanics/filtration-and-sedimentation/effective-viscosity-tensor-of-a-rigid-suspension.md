# Effective viscosity tensor of a suspension of rigid particles

The effective viscosity tensor of a random suspension of rigid particles in a Stokes fluid is the quadratic form on trace-free symmetric matrices given by the least mean dissipation of a velocity correction with stationary gradient that keeps every particle rigid.

Let $d \ge 2$ and let $(\Omega, \mathbb P)$ be a probability space with expectation $\mathbb E$. Let $\mathcal P = \{x_n\}_n$ be a random point process in $\mathbb R^d$ and, for each $n$, let $I_n^\circ$ be a random simply connected open subset of the unit ball $B$ with $\int_{I_n^\circ} y\,dy = 0$; put $I_n = x_n + I_n^\circ$ and $I = \bigcup_n I_n$. Assume, for some $\rho > 0$:

- the point process $\mathcal P$ and the random set $I$ are stationary and ergodic under translations of $\mathbb R^d$;
- $I_n \cap I_m = \emptyset$ almost surely for all $n \ne m$;
- each $I_n^\circ$ almost surely satisfies interior and exterior ball conditions with radius $\rho$.

Write $\mathbb M_0^{\mathrm{sym}}$ for the real symmetric trace-free $d \times d$ matrices with $E : F = \operatorname{tr}(E^{\mathsf T}F)$ and $|E|^2 = E : E$, and $D(\psi) = (\nabla\psi + \nabla\psi^{\mathsf T})/2$ for a vector field $\psi$.

**Definition.** The effective viscosity tensor $\bar B$ of $I$ is the quadratic form on $\mathbb M_0^{\mathrm{sym}}$, with values in $[0, \infty]$, given for $E \in \mathbb M_0^{\mathrm{sym}}$ by

$$
E : \bar B E = \inf\Big\{\mathbb E\big[|D(\psi) + E|^2\big] \;:\; \psi \in L^2\big(\Omega; H^1_{\mathrm{loc}}(\mathbb R^d)^d\big),\ \nabla\psi \text{ stationary},\ \operatorname{div}\psi = 0,\ (D(\psi) + E)|_I = 0,\ \mathbb E[D(\psi)] = 0\Big\}.
$$

The constraint $(D(\psi) + E)|_I = 0$ makes the velocity $Ex + \psi$ rigid on each particle, which is free to translate and rotate; with no particles the form is $|E|^2$. A set of particles periodic under a lattice is the instance in which expectations are replaced by averages over one period.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); read in [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3), Section 1.4.1, p. 13: Assumption (Hρ), the variational definition (1.24) of the effective viscosity, and footnote 2, which allows periodic sets with the expectation replaced by the average over a period. The published memoir states Assumption (Hρ) in Section 1.4.1, p. 15, with simply connected shapes.
