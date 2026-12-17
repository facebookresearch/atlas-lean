# Electrostatic energy of a charge distribution as field energy

For a smooth localized charge density, the interaction energy $\tfrac12\iint \rho\rho/(4\pi\epsilon_0 r_{12})$ equals $\tfrac12\int\rho\phi$ and equals the integral of the field energy density $\tfrac{\epsilon_0}{2}|E|^2$ over all space.

Let $\rho \in C_c^2(\mathbb R^3)$ be real valued, $\epsilon_0 > 0$, $\phi(x) = (4\pi\epsilon_0)^{-1} \int \rho(y)/|x - y|\, dy$ its Coulomb potential and $E = -\nabla\phi$. Then all three integrals below converge and

$$\frac12 \iint \frac{\rho(x)\rho(y)}{4\pi\epsilon_0 |x - y|}\, dx\, dy = \frac12 \int_{\mathbb R^3} \rho\, \phi\, dV = \frac{\epsilon_0}{2} \int_{\mathbb R^3} |E|^2\, dV .$$

In particular the electrostatic energy of every such distribution is nonnegative, and it is zero only for $\rho = 0$. The energy density $u = \epsilon_0 |E|^2/2$ is the static case of the electromagnetic energy density.

## Depends on

None.

## Proof depends on

- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)

## Expansion

The first equality is Fubini. A good expansion adds pages for the three facts the second needs: (1) the Newtonian potential of a $C_c^2$ density is $C^2$ and solves Poisson's equation $-\epsilon_0 \Delta\phi = \rho$; (2) the decay bounds $\phi = O(1/|x|)$ and $\nabla\phi = O(1/|x|^2)$ as $|x| \to \infty$; (3) Green's first identity $\int_{B_R} \phi\, \Delta\phi = \oint_{\partial B_R} \phi\, \partial_n\phi - \int_{B_R} |\nabla\phi|^2$ on balls. Then $\int_{B_R}\rho\phi = \epsilon_0\int_{B_R}|\nabla\phi|^2 - \epsilon_0\oint \phi\,\partial_n\phi$, and the boundary term is $O(1/R)$. A good expansion adds pages for (1)–(3); (1) can build on the fundamental solution of the Laplacian. Positivity then follows since $E = 0$ forces $\rho = -\epsilon_0\Delta\phi = 0$.

- Prove that $\frac12\iint\rho(x)\rho(y)/(4\pi\epsilon_0|x-y|)\,dx\,dy=\frac12\int\rho\,\phi\,dV$ (Feynman et al., 2010, §8-5, Eqs. (8.27)–(8.28)).
- Prove that $\phi\in C^2(\mathbb R^3)$ (not covered in Feynman et al., 2010, §8-5).
- Prove that $-\epsilon_0\Delta\phi=\rho$ (used without proof in Feynman et al., 2010, §8-5, Eq. (8.32), citing Chapter 6).
- Prove that for every $R>0$, with $B_R$ the open ball of radius $R$ about the origin, $\nu$ its outward unit normal and $dS$ surface measure on $\partial B_R$, $\int_{B_R}\phi\,\Delta\phi\,dV=\int_{\partial B_R}\phi\,\nabla\phi\cdot\nu\,dS-\int_{B_R}|\nabla\phi|^2\,dV$ (Feynman et al., 2010, §8-5, Eqs. (8.33)–(8.34)).
- Prove that $\phi(x)=O(1/|x|)$ and $|\nabla\phi(x)|=O(1/|x|^2)$ as $|x|\to\infty$ (stated without proof in Feynman et al., 2010, §8-5, after Eq. (8.34)).
- Prove that $\int_{\partial B_R}\phi\,\nabla\phi\cdot\nu\,dS=O(1/R)$ as $R\to\infty$ (Feynman et al., 2010, §8-5, Eq. (8.35)).
- Prove that if $\int_{\mathbb R^3}|E|^2\,dV=0$ then $E=0$ everywhere (not covered in Feynman et al., 2010, §8-5).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 8-5, Eqs. (8.27)–(8.35); free online edition, California Institute of Technology, [Chapter 8](https://www.feynmanlectures.caltech.edu/II_08.html).
