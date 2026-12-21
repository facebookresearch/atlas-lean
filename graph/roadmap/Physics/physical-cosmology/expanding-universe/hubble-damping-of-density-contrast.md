# Hubble damping of the linear density contrast

Consider a Newtonian fluid in three dimensions on an open time interval $I$. In place of the [static Jeans model](../../astrophysics/galactic-dynamics/jeans-instability-of-a-uniform-medium.md), use a homogeneous expanding background with mass density $\bar\rho(t)>0$, scale factor $a(t)>0$ and Hubble rate $H=\dot a/a>0$. Take $a$ and $\bar\rho$ smooth, with $\bar\rho a^3$ constant. For a differentiable barotropic pressure law $p$, assume $p'(\bar\rho(t))\ge 0$ for every $t\in I$ and set $c_s^2(t)=p'(\bar\rho(t))$. Let $G>0$ be Newton's constant.

Write $r=a(t)x$ for physical position, with $x\in\mathbb R^3$ comoving. The perturbation variables are the fractional density change $\delta=(\rho-\bar\rho)/\bar\rho$ for mass density $\rho$, the velocity $v$ relative to $Hr$, and $\phi$, the perturbation of the Newtonian potential. Dots hold $x$ fixed; $\nabla$, $\nabla\cdot$ and $\Delta$ are the gradient, divergence and Laplacian in $x$.

Suppose the real fields $\delta,\phi$ and vector field $v$ are $C^2$ on $I\times\mathbb R^3$ and satisfy the classical linearised Euler–Poisson system

$$
\dot\delta=-\frac{1}{a}\nabla\cdot v,\qquad
\dot v+Hv=-\frac{1}{a}\bigl(c_s^2\nabla\delta+\nabla\phi\bigr),\qquad
\Delta\phi=4\pi G a^2\bar\rho\,\delta.
$$

Then the contrast satisfies

$$
\ddot\delta+2H\dot\delta-\frac{c_s^2}{a^2}\Delta\delta-4\pi G\bar\rho\,\delta=0.
$$

## Depends on

None.

## Proof depends on

- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): applied locally to each component of $v$.

## Sources

- T. Buchert and A. Domínguez, [*Adhesive gravitational clustering*](https://arxiv.org/pdf/astro-ph/0502318v2#page=11), Astronomy & Astrophysics 438 (2005), 443–460. The [authors' record](https://arxiv.org/abs/astro-ph/0502318v2) identifies v2 with the published text. See §3, pp. 5–7, (10), (13), (16)–(18), and §4.1, p. 11, (33)–(34). Here $x$ is their $q$, $\bar\rho$ is $\rho_H$ and $\delta$ is their first-order contrast. The nonnegativity assumption keeps the length $\lambda$ in (18) real, with $4\pi G\bar\rho\,\lambda^2(\bar\rho)=p'(\bar\rho)$ in (34). The statement concerns the linear system itself, not the accuracy of a fluid closure.
- P. Coles and K. Spencer, [*A Wave-Mechanical Approach to Cosmic Structure Formation*](https://arxiv.org/pdf/astro-ph/0212433v2#page=2), MNRAS 342 (2003), 176, [accepted manuscript](https://arxiv.org/abs/astro-ph/0212433v2), §§2.2–2.3, pp. 2–3, (8)–(12), (15), (17)–(18), for the potential, comoving variables and linear equations. The pressure perturbation is $p'(\bar\rho)\bar\rho\,\delta$ here, as in Buchert and Domínguez (33). The Poisson source is the density perturbation as in Coles and Spencer (18), not a second subtraction of the background as printed in Buchert and Domínguez (31c).
- For comparison, P.-H. Chavanis, [*Growth of perturbations in an expanding universe with Bose-Einstein condensate dark matter*](https://arxiv.org/pdf/1103.2698v1#page=6), preprint arXiv:1103.2698v1, §§3–4, pp. 4–5, (15)–(18), (24), (26) and (30); §5, p. 6, (39)–(42) and the classical case immediately below (42), with $\hbar=0$. Publisher copy: Astronomy & Astrophysics 537 (2012), A127 (not read; unverified).
- D. Tong, [*Cosmology*](https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf#page=143), Cambridge, Michaelmas 2019, PDF dated 11 May 2026, §3.1.3, pp. 135–140, (3.14), (3.17), (3.19)–(3.20) and (3.24)–(3.27). Tong's $m\bar n$ is the background mass density here; the gravity term is written without dividing by the sound speed.
