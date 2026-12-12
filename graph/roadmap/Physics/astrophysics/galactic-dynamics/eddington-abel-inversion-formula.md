# Eddington's Abel inversion theorem for isotropic spherical galaxies

For a spherical stellar system whose distribution function depends only on energy, the density as a function of the potential determines the distribution function uniquely through an Abel integral equation. Eddington's formula inverts it explicitly and gives a test for whether a given density–potential pair can be produced by a non-negative isotropic distribution function.

Setting: Let $\Psi(r)=-\Phi(r)+\Phi_0$ be the relative potential of a spherical system, positive and strictly decreasing in $r$ with $\Psi\to0$ at the edge or at infinity, and let $\mathcal E=\Psi-\frac12v^2$ be the relative energy. Because $\Psi$ is monotone, the mass density can be written $\nu=\nu(\Psi)$ for $0< \Psi\le\Psi(0)$. An ergodic distribution function is a function $f(\mathcal E)$ with $f=0$ for $\mathcal E\le0$, and it generates the density

$$
\nu(\Psi)=4\pi\int_0^\Psi f(\mathcal E)\sqrt{2(\Psi-\mathcal E)}\,d\mathcal E.
$$

**Theorem (Eddington 1916).** Assume $\nu(0)=0$ and let $\nu\in C^1([0,\Psi(0)])\cap C^2((0,\Psi(0)])$ with $d^2\nu/d\Psi^2$ integrable near $0$. Then the integral equation above has at most one solution $f$ in the class of locally integrable functions, up to equality for almost every accessible energy $0<\mathcal E<\Psi(0)$, given by

$$
f(\mathcal E)=\frac{1}{\sqrt8\,\pi^2}\frac{d}{d\mathcal E}\int_0^{\mathcal E}\frac{d\nu}{d\Psi}\frac{d\Psi}{\sqrt{\mathcal E-\Psi}}=\frac{1}{\sqrt8\,\pi^2}\left[\int_0^{\mathcal E}\frac{d^2\nu}{d\Psi^2}\frac{d\Psi}{\sqrt{\mathcal E-\Psi}}+\frac{1}{\sqrt{\mathcal E}}\left(\frac{d\nu}{d\Psi}\right)_{\Psi=0}\right].
$$

The pair $(\nu,\Psi)$ arises from a non-negative ergodic distribution function if and only if $\int_0^{\mathcal E}\frac{d\nu}{d\Psi}\frac{d\Psi}{\sqrt{\mathcal E-\Psi}}$ is a non-decreasing function of $\mathcal E$.

## Depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)

## Proof depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)

## Expansion

1. Use the Jeans theorem to justify that an isotropic steady spherical system has $f=f(\mathcal E)$.
2. Compute $\nu(\Psi)$ by integrating $f(\Psi-\frac12v^2)$ over velocity space in spherical coordinates and changing variables to $\mathcal E$.
3. Differentiate with respect to $\Psi$ to obtain the Abel equation $\frac{1}{\sqrt8\,\pi}\frac{d\nu}{d\Psi}=\int_0^\Psi\frac{f(\mathcal E)\,d\mathcal E}{\sqrt{\Psi-\mathcal E}}$.
4. Prove the Abel inversion formula $g(\Psi)=\int_0^\Psi\frac{h(\mathcal E)\,d\mathcal E}{\sqrt{\Psi-\mathcal E}}\Rightarrow h(\mathcal E)=\frac1\pi\frac{d}{d\mathcal E}\int_0^{\mathcal E}\frac{g(\Psi)\,d\Psi}{\sqrt{\mathcal E-\Psi}}$ and uniqueness in $L^1_{\mathrm{loc}}$.
5. Integrate by parts to obtain the second form, and read off the non-negativity criterion.

## Sources

- A. S. Eddington, "The distribution of stars in globular clusters," Monthly Notices of the Royal Astronomical Society 76 (1916), 572–585. DOI: 10.1093/mnras/76.7.572. Original inversion of density into an energy-dependent distribution function.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 4.3 "DFs for spherical systems" (ergodic DFs and Eddington's formula) and Appendix B (Abel integral equation).
