# Maclaurin–Jacobi–Dedekind bifurcation theorem for rotating fluid ellipsoids

Homogeneous self-gravitating incompressible fluids admit exact ellipsoidal equilibria. Rigidly rotating oblate spheroids (Maclaurin) exist for every eccentricity, triaxial rigidly rotating ellipsoids (Jacobi) branch off the Maclaurin sequence at a single eccentricity, and each Jacobi ellipsoid has a twin (Dedekind) whose figure is at rest while the fluid circulates inside it.

Setting: A homogeneous incompressible fluid of density $\rho$ fills the ellipsoid $\sum_ix_i^2/a_i^2\le1$ with $a_1\ge a_2\ge a_3>0$. With $\Delta(u)=\sqrt{(a_1^2+u)(a_2^2+u)(a_3^2+u)}$ define the index symbols

$$
A_i=a_1a_2a_3\int_0^\infty\frac{du}{(a_i^2+u)\Delta},\qquad A_{ij}=a_1a_2a_3\int_0^\infty\frac{du}{(a_i^2+u)(a_j^2+u)\Delta},\qquad B_{ij}=a_1a_2a_3\int_0^\infty\frac{u\,du}{(a_i^2+u)(a_j^2+u)\Delta},
$$

so that the interior potential is $\Phi=-\pi G\rho\left(I-\sum_iA_ix_i^2\right)$ with $I=\sum_iA_ia_i^2$. Rotation is about the $x_3$-axis with angular velocity $\Omega$. For a spheroid $a_1=a_2$ write $e=\sqrt{1-a_3^2/a_1^2}$.

**Theorem (Maclaurin 1742; Jacobi 1834; Dedekind 1860; Chandrasekhar 1969).**

1. Maclaurin spheroids: for every $e\in(0,1)$ the spheroid is an equilibrium when it rotates rigidly with the angular velocity given below, and $\Omega^2/(\pi G\rho)$ attains its maximum $\approx0.4493$ at $e\approx0.9300$:

    $$
    \frac{\Omega^2}{\pi G\rho}=\frac{2\sqrt{1-e^2}}{e^3}\left(3-2e^2\right)\arcsin e-\frac{6(1-e^2)}{e^2}
    $$

2. Jacobi ellipsoids: a triaxial ellipsoid $a_1>a_2>a_3$ is an equilibrium in rigid rotation about $x_3$ with some angular velocity if and only if $a_1^2a_2^2A_{12}=a_3^2A_3$, and the angular velocity is then determined by $\Omega^2=2\pi G\rho B_{12}$. These solutions form one sequence that bifurcates from the Maclaurin sequence at $e\approx0.8127$, where $\Omega^2/(\pi G\rho)\approx0.3742$.
3. Dedekind ellipsoids: for every Jacobi ellipsoid the congruent ellipsoid at rest in an inertial frame, with internal velocity field of uniform vorticity $\mathbf u=\Lambda\left(-\frac{a_1}{a_2}x_2,\frac{a_2}{a_1}x_1,0\right)$ and $|\Lambda|$ equal to the Jacobi angular velocity, is a steady solution of the Euler–Poisson equations (Dedekind's theorem: the roles of figure rotation and internal circulation may be interchanged).

## Depends on

- [Chandrasekhar's tensor virial theorem](../galactic-dynamics/chandrasekhar-tensor-virial-theorem.md)

## Proof depends on

- [Chandrasekhar's tensor virial theorem](../galactic-dynamics/chandrasekhar-tensor-virial-theorem.md)

## Expansion

1. Derive the interior potential of a homogeneous ellipsoid, the identity $\sum_iA_i=2$ and the algebraic relations linking $A_{ij}$, $B_{ij}$ and $A_i$.
2. Write the steady Euler equations in the rotating frame for a velocity field linear in $x$, and reduce equilibrium to the condition that the total potential is constant on the boundary.
3. For spheroids, evaluate $A_1=A_2$ and $A_3$ in closed form and derive the Maclaurin relation; locate its maximum.
4. For triaxial figures, subtract the boundary conditions for $x_1$ and $x_2$ to obtain $a_1^2a_2^2A_{12}=a_3^2A_3$ and $\Omega^2=2\pi G\rho B_{12}$.
5. Show that the Jacobi condition has solutions only for $a_1\neq a_2$ beyond the bifurcation point, and compute the bifurcation eccentricity $e\approx0.8127$.
6. Verify with the tensor virial equations that interchanging figure rotation and internal vorticity preserves equilibrium, giving the Dedekind ellipsoids.

## Sources

- S. Chandrasekhar, Ellipsoidal Figures of Equilibrium, Yale University Press, 1969. ISBN 978-0-300-01116-6. Chapters "The Maclaurin spheroids", "The Jacobi ellipsoids" and "The Riemann ellipsoids" (including Dedekind's theorem).
