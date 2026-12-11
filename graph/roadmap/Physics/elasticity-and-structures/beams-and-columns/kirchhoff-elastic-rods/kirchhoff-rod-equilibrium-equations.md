# Kirchhoff rod static equilibrium equations

The static equilibrium of a Kirchhoff elastic rod under distributed external force density $\mathbf{f}$ and couple density $\mathbf{l}$ is governed by the differential balance of internal force $\mathbf{n}$ and internal moment $\mathbf{m}$ closed by a linear elastic constitutive relation in the Darboux curvatures and twist.

**Definition.** Let $(\mathbf{r}, \mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3)$ be an inextensible unshearable rod configuration on $[0, L]$ ($L > 0$) with Darboux strain vector $\mathbf{u} = \kappa_1 \mathbf{d}_1 + \kappa_2 \mathbf{d}_2 + \tau \mathbf{d}_3$ and intrinsic (stress-free) curvature-twist vector $\hat{\mathbf{u}}(s) = \hat\kappa_1(s)\mathbf{d}_1 + \hat\kappa_2(s)\mathbf{d}_2 + \hat\tau(s)\mathbf{d}_3$. Fix positive principal bending rigidities $B_1 > 0$, $B_2 > 0$ and torsional rigidity $C > 0$, and let $\mathbf{f}, \mathbf{l} \in C^0([0, L]; \mathbb{R}^3)$ be distributed external force and couple per unit arc length.

The **Kirchhoff static equilibrium equations** for the $C^1$ internal resultant force $\mathbf{n} \colon [0, L] \to \mathbb{R}^3$ and internal resultant moment $\mathbf{m} \colon [0, L] \to \mathbb{R}^3$ are

$$
\mathbf{n}'(s) + \mathbf{f}(s) = \mathbf{0},
$$

$$
\mathbf{m}'(s) + \mathbf{d}_3(s) \times \mathbf{n}(s) + \mathbf{l}(s) = \mathbf{0},
$$

closed by the linear elastic **Kirchhoff constitutive law**

$$
\mathbf{m}(s) = B_1\bigl(\kappa_1(s) - \hat\kappa_1(s)\bigr)\mathbf{d}_1(s) + B_2\bigl(\kappa_2(s) - \hat\kappa_2(s)\bigr)\mathbf{d}_2(s) + C\bigl(\tau(s) - \hat\tau(s)\bigr)\mathbf{d}_3(s).
$$

A rod is **isotropic** (transversely symmetric) when $B_1 = B_2 = B > 0$ and **naturally straight and untwisted** when $\hat{\mathbf{u}} \equiv \mathbf{0}$.

## Depends on

- [Cosserat director frame and Darboux strain vector of an inextensible rod](cosserat-rod-director-frame-and-darboux-vector.md)

## Proof depends on

None.

## Sources

- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 8, Section 8.2, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Section 3.3, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
