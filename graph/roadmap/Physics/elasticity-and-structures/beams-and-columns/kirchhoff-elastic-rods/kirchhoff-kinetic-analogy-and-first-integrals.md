# Kirchhoff kinetic analogy and conserved first integrals

For a naturally straight, isotropic Kirchhoff rod free of distributed loads, the spatial equilibrium equations are mathematically isomorphic to the Euler equations of a heavy symmetric Lagrange spinning top, yielding four explicit conserved first integrals along the arc length.

**Theorem (Kirchhoff kinetic analogy).** Let $(\mathbf{r}, \mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3, \mathbf{n}, \mathbf{m})$ be a $C^2$ solution of the Kirchhoff rod equilibrium equations on $[0, L]$ free of distributed loads ($\mathbf{f} \equiv \mathbf{0}$, $\mathbf{l} \equiv \mathbf{0}$), naturally straight ($\hat{\mathbf{u}} \equiv \mathbf{0}$), and isotropic ($B_1 = B_2 = B > 0$, $C > 0$). Then:

**1. (Lagrange-top isomorphism.)** Interpreting arc length $s$ as time, $\mathbf{u}$ as angular velocity, $\operatorname{diag}(B, B, C)$ as the body inertia tensor, and $-\mathbf{n}$ as the constant gravitational force vector, the moment balance $\mathbf{m}' + \mathbf{d}_3 \times \mathbf{n} = \mathbf{0}$ coincides with the Euler equation of a heavy symmetric spinning top pivoted at a fixed point.

**2. (Four conserved first integrals.)** Along $[0, L]$, the following quantities are constant in $s$:

$$
\mathbf{n}(s) \equiv \mathbf{n}_0, \qquad m_3(s) = C\tau(s) \equiv M_3,
$$

$$
H(s) = \frac{1}{2} B\bigl(\kappa_1(s)^2 + \kappa_2(s)^2\bigr) + \mathbf{n}_0 \cdot \mathbf{d}_3(s) \equiv H_0, \qquad J(s) = \mathbf{m}(s) \cdot \mathbf{n}_0 \equiv J_0.
$$

In particular, the material twist rate $\tau(s) = M_3 / C$ is constant along the entire rod.

## Depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Cosserat director frame and Darboux strain vector of an inextensible rod](cosserat-rod-director-frame-and-darboux-vector.md)

## Proof depends on

- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)
- [Cosserat director frame and Darboux strain vector of an inextensible rod](cosserat-rod-director-frame-and-darboux-vector.md)

## Sources

- M. Nizette and A. Goriely, "Towards a classification of Euler–Kirchhoff filaments", *Journal of Mathematical Physics* 40 (1999), 2830–2866, Section II, [doi:10.1063/1.532731](https://doi.org/10.1063/1.532731).
- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 8, Section 8.5, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- A. E. H. Love, *A Treatise on the Mathematical Theory of Elasticity*, 4th ed. (Cambridge University Press, 1927), Chapter XVIII, Article 260, [ISBN 978-1-107-61809-1](https://www.cambridge.org/9781107618091).
