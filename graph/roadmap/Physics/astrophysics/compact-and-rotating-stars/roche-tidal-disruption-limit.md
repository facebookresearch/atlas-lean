# Roche tidal-disruption limit theorem

A self-gravitating fluid satellite in synchronous circular orbit about a massive primary is stretched into an ellipsoid by the tidal field. Ellipsoidal equilibria exist only while the tidal strength does not exceed a maximum value, which translates into a minimum orbital distance, the Roche limit, inside which a purely self-gravitating fluid body has no such ellipsoidal equilibrium.

Setting: A homogeneous incompressible satellite of mass $M$ and density $\rho$ moves on a circular orbit of radius $R$ about a point mass $M'$, rotating synchronously with $\Omega^2=G(M+M')/R^3$; write $p=M/M'$ and $\mu=GM'/R^3$, so $\Omega^2=\mu(1+p)$. In the frame corotating with the orbit, centered on the satellite, the tidal potential is truncated at quadratic order (the Roche problem). The satellite occupies an ellipsoid with semi-axes $a_1$ along the line of centers, $a_2$ along the orbital motion and $a_3$ along the rotation axis, and $A_i$ are the index symbols of the ellipsoid.

**Theorem (Roche 1849; Chandrasekhar 1963, 1969).**

1. The ellipsoid is an equilibrium if and only if

    $$
    a_1^2\left(2\pi G\rho A_1-\Omega^2-2\mu\right)=a_2^2\left(2\pi G\rho A_2-\Omega^2+\mu\right)=a_3^2\left(2\pi G\rho A_3+\mu\right)>0.
    $$

2. For each mass ratio $p$ these Roche ellipsoids form a one-parameter sequence along which $\mu/(\pi G\rho)$ attains a finite maximum $\hat\mu(p)$ at finite elongation, and no ellipsoidal equilibrium exists when $\mu/(\pi G\rho)>\hat\mu(p)$.
3. If the primary is a sphere of radius $R'$ and density $\rho'$, then equilibrium requires

    $$
    R\ge\left(\frac{4\rho'}{3\rho\,\hat\mu(p)}\right)^{1/3}R'.
    $$

In the limit $p\to0$ the coefficient of $R'(\rho'/\rho)^{1/3}$ is approximately $2.455$; Roche's original approximate value was $2.44$.

## Depends on

- [Maclaurin–Jacobi–Dedekind bifurcation theorem for rotating fluid ellipsoids](maclaurin-jacobi-dedekind-ellipsoids.md)
- [Chandrasekhar's tensor virial theorem](../galactic-dynamics/chandrasekhar-tensor-virial-theorem.md)

## Proof depends on

- [Chandrasekhar's tensor virial theorem](../galactic-dynamics/chandrasekhar-tensor-virial-theorem.md)
- [Maclaurin–Jacobi–Dedekind bifurcation theorem for rotating fluid ellipsoids](maclaurin-jacobi-dedekind-ellipsoids.md)

## Expansion

1. Expand the potential of $M'$ about the satellite center to second order, giving the tidal term $-\frac{\mu}{2}(2x_1^2-x_2^2-x_3^2)$ after removing the linear term balanced by the orbital motion.
2. Add the centrifugal potential $-\frac12\Omega^2(x_1^2+x_2^2)$ and the self-potential $\pi G\rho\sum_iA_ix_i^2$ up to a constant.
3. Require the total potential to be constant on the ellipsoid and the pressure to be positive inside, giving the displayed equalities.
4. Parametrize solutions by the axis ratios and prove that $\mu/(\pi G\rho)$ is bounded along the sequence, attaining a maximum $\hat\mu(p)$.
5. Rewrite $\mu/(\pi G\rho)=\frac43(\rho'/\rho)(R'/R)^3$ and convert the bound into the minimum orbital radius.
6. Evaluate $\hat\mu(0)$ numerically to recover Roche's coefficient.

## Sources

- S. Chandrasekhar, "The equilibrium and the stability of the Roche ellipsoids," The Astrophysical Journal 138 (1963), 1182. DOI: 10.1086/147716. Equilibrium conditions and limiting tidal strength of Roche ellipsoids.
- S. Chandrasekhar, Ellipsoidal Figures of Equilibrium, Yale University Press, 1969. ISBN 978-0-300-01116-6. Chapter "The Roche ellipsoids".
- É. Roche, "La figure d'une masse fluide soumise à l'attraction d'un point éloigné," Mémoires de la Section des Sciences, Académie des Sciences et Lettres de Montpellier 1 (1849), 243–262. Original derivation of the limit with coefficient $2.44$.
