# Multi-shell concentric-sphere Legendre expansion of the EEG forward potential

In a concentric spherical head, the same transmission factor multiplies the radial and tangential dipole contributions of each degree. It depends on the conductivity and radius ratios of the layers.

**Theorem (de Munck 1988; Zhang 1995).** Consider $M\ge1$ concentric layers in $\mathbb R^3$ with radii $0<r_1<\cdots<r_M=R$, constant conductivities $\sigma_1,\ldots,\sigma_M>0$ from the centre outwards and zero conductivity outside. Let the dipole have position $r_0=a u$, $0<a<r_1$, and moment $q\in\mathbb R^3$. Write $r=R w$ for the scalp electrode, with $|u|=|w|=1$.

Use the potential $V$ with the infinite-medium singularity $V_\infty$ of conductivity $\sigma_1$: $V-V_\infty$ is harmonic throughout the inner ball and $V$ is harmonic in the other layers. The regular part in the ball and the outer layer potentials are $C^2$ up to their respective boundaries. Both $V$ and $\sigma\partial_\rho V$ are continuous across the interfaces, where $\rho$ is distance from the centre. At $\rho=R$ the radial derivative vanishes and the surface mean of $V$ is zero.

Set $\cos\gamma=u\cdot w$ for $0\le\gamma\le\pi$, $q_r=q\cdot u$ and $q_t=|q-q_r u|$. For $0<\gamma<\pi$ and $q_t>0$, let $\psi$ be the angle between $q-q_r u$ and $w-u\cos\gamma$. Use $P_n(1)=1$ and the convention **without** the Condon–Shortley phase, $P_n^1(\cos\gamma)=\sin\gamma\,P_n'(\cos\gamma)$. The tangential term is zero when $q_t\sin\gamma=0$, independently of $\psi$.

Then the scalp potential is given by the absolutely convergent series

$$
V(r)=\frac{1}{4\pi\sigma_M R^2}\sum_{n=1}^{\infty}
\frac{2n+1}{n}\,f_n\,\left(\frac aR\right)^{n-1}
\Bigl(n q_r P_n(\cos\gamma)+q_t P_n^1(\cos\gamma)\cos\psi\Bigr).
$$

Here $f_n=\sigma_M/(\sigma_1 B_1)>0$, with $B_1$ the second component of the [inward transfer](spherical-harmonic-shell-transfer.md) of $((n+1)/n,1)^\mathsf{T}$ through the $M-1$ interfaces from the scalp. For a single homogeneous sphere $f_n=1$.

## Depends on

- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md): the Neumann reference ambiguity for regular potentials.
- [Equivalent current dipole and infinite-homogeneous-medium fields](current-dipole-forward-potential-and-infinite-field.md): the prescribed singular part.
- [Associated Legendre functions on the interval](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md): the ordinary polynomial and the opposite sign convention for order one.
- [Potential and normal current across a spherical conductivity jump](spherical-conductivity-jump.md): the transmission conditions.
- [Inward transfer of a spherical harmonic across conducting shells](spherical-harmonic-shell-transfer.md): the normalized matrix product defining $f_n$.

## Proof depends on

- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md): uniqueness up to a constant for the difference of two solutions with the same singularity.
- [Equivalent current dipole and infinite-homogeneous-medium fields](current-dipole-forward-potential-and-infinite-field.md): the infinite-medium solution.
- [Legendre expansion of a current dipole in a homogeneous medium](dipole-legendre-expansion-in-a-homogeneous-medium.md): the decaying coefficients in the innermost layer outside the source radius.
- [Legendre polynomial eigenmodes](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/finite-energy-legendre-polynomial-basis.md): orthogonality to the constant mode.
- [Potential and normal current across a spherical conductivity jump](spherical-conductivity-jump.md): the weak interface law.
- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): the boundary terms in the weak Neumann equation.
- [Smooth approximation up to the boundary](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): density of smooth tests in $H^1$ on the ball.
- [Inward transfer of a spherical harmonic across conducting shells](spherical-harmonic-shell-transfer.md): the two radial branches and the insulating solution in each degree.
- [Uniform truncation error for the spherical EEG series](spherical-eeg-uniform-truncation-error.md): absolute convergence on the scalp.

## Expansion

- The spherical harmonic expansion of a harmonic function on an annulus with both radial branches.
- Normal convergence through two spatial derivatives of the regular inner correction and the outer shell series up to the interfaces.

## Sources

- J. C. de Munck, "The potential distribution in a layered anisotropic spheroidal volume conductor", *Journal of Applied Physics* 64(2) (1988), 464–470, [doi:10.1063/1.341983](https://doi.org/10.1063/1.341983).
- Z. Zhang, "A fast method to compute surface potentials generated by dipoles within multilayer anisotropic spheres", *Physics in Medicine and Biology* 40(3) (1995), 335–349, [doi:10.1088/0031-9155/40/3/001](https://doi.org/10.1088/0031-9155/40/3/001).
- J. C. Mosher, R. M. Leahy and P. S. Lewis, "EEG and MEG: Forward solutions for inverse methods", *IEEE Transactions on Biomedical Engineering* 46(3) (1999), 245–259, Section II.B, [doi:10.1109/10.748978](https://doi.org/10.1109/10.748978).
