# Mie coefficients from nonsingular matching

Take one degree $n\ge1$ of the plane wave incident on a homogeneous nonmagnetic sphere of radius $a>0$ in vacuum. Write $x=ka$ with vacuum wavenumber $k>0$, and let $m\ne0$ be the complex relative refractive index, with relative permittivity $m^2$. For the regular and outgoing Riccati–Bessel functions put

$$
P=\psi_n(x),\quad Q=\psi_n'(x),\quad X=\xi_n(x),\quad Y=\xi_n'(x),\quad
J=\psi_n(mx),\quad K=\psi_n'(mx).
$$

Primes differentiate the whole function in its own argument. Use the scattered electric wave $A_n(i a_n\mathbf N_{e1n}^{(3)}-b_n\mathbf M_{o1n}^{(3)})$ at radius $r>a$, with argument $kr$, angular frequency $\omega>0$ and incident prefactor $A_n=i^n(2n+1)/(n(n+1))$ and time factor $e^{-i\omega t_0}$ at time $t_0$.

Here $i^2=-1$. Suppose the tangential matching equations for electric and magnetic coefficients $a_n,b_n$ and scaled internal amplitudes $s,t$ are

$$
\begin{aligned}
P-a_nX&=s mJ, & Q-a_nY&=s K,\\
P-b_nX&=t J,  & Q-b_nY&=t mK.
\end{aligned}
$$

If $mJY-XK\ne0$ and $JY-mXK\ne0$, the system has a unique complex solution, with

$$
a_n=\frac{mJQ-PK}{mJY-XK},\qquad
b_n=\frac{JQ-mPK}{JY-mXK}.
$$

## Depends on

- [Order-one vector spherical waves](order-one-vector-spherical-waves.md): $\psi_n,\xi_n$ and the outgoing wave convention.
- [Multipoles of a linearly polarized plane wave](multipoles-of-a-linearly-polarized-plane-wave.md): normalization of the incident partial waves.

## Proof depends on

- [Coordinates of the Cramer map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/cramer-s-replacement-column-formula/coordinates-of-the-cramer-map.md): the replacement-column determinants for the two linear systems.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, §§2.4–2.5, pp. 4–5, (11), (15)–(25), with zero surface admittance and unit relative permeability. The outgoing coefficients relative to the incident ones in (17) are $-b_n$ and $-a_n$.
- D. C. Tzarouchis, P. Ylä-Oijala and A. Sihvola, [*Unveiling the scattering behavior of small spheres*](https://arxiv.org/pdf/1606.05523v4), Physical Review B 94 (2016), 140301, arXiv:1606.05523v4, p. 1, (1)–(2), with relative permeability one. These formulas use derivatives of the radial products, not just of the spherical Bessel factors.
