# Linearized Ginzburg–Landau upper critical field

Consider a bulk superconductor in a uniform applied field $B\hat{\mathbf z}$,
with $B>0$. Take the Ginzburg–Landau coefficients $\alpha<0$, $\beta>0$,
effective mass $m^*>0$, charge $q^*\ne 0$, reduced Planck constant $\hbar>0$
and vacuum permeability $\mu_0>0$. Write $\xi_{\mathrm{GL}}$ for the coherence
length, $\lambda_{\mathrm{GL}}$ for the penetration depth,
$\kappa_{\mathrm{GL}}=\lambda_{\mathrm{GL}}/\xi_{\mathrm{GL}}$ and
$B_c=\sqrt{\mu_0\alpha^2/\beta}$ for the thermodynamic critical field.

In the gauge $\mathbf A_0=\tfrac B2(-y,x,0)$, a bulk nucleation mode is a
solution of the linearized equation on $\mathbb R^3$

$$
\frac{1}{2m^*}(-i\hbar\nabla-q^*\mathbf A_0)^2\psi=|\alpha|\psi,
\qquad \psi(x,y,z)=u(x,y)e^{ikz},
$$

with $k\in\mathbb R$ and a nonzero complex $C^2$ function
$u\in L^2(\mathbb R^2)$. Only the transverse profile must be square integrable.

The lowest Landau level, the least eigenvalue of the transverse operator
(the left-hand operator at $k=0$), is $\hbar |q^*|B/(2m^*)$.
A bulk nucleation mode exists exactly when $B\le B_{c2}$, where the upper critical
field and flux quantum are

$$
B_{c2} = \frac{\Phi_0}{2\pi\xi_{\mathrm{GL}}^2} = \sqrt{2}\,\kappa_{\mathrm{GL}}\,B_c, \qquad \Phi_0 = \frac{2\pi\hbar}{|q^*|}.
$$

## Depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Ginzburg–Landau free-energy functional and characteristic lengths of a superconductor](ginzburg-landau-superconducting-free-energy.md)
- [Orthonormality of harmonic oscillator eigenstates](../../harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Expansion

State the sharp lower bound for the transverse magnetic Hamiltonian, its
ground states and the dispersion relation for longitudinal wave number $k$.

## Sources

- A. A. Abrikosov, "On the magnetic properties of superconductors of the second group", *Soviet Physics JETP* 5, 1174–1182 (1957).
- E. Sandier and S. Serfaty, *Vortices in the Magnetic Ginzburg–Landau Model* (Birkhäuser, 2007), Chapters 1–2, [doi.org](https://doi.org/10.1007/978-0-8176-4550-2).
