# Mean-value inequality for $J$-holomorphic curves

Below a uniform local energy threshold $\hbar > 0$, the squared derivative norm at the center of a $J$-holomorphic disk is controlled by the average energy on the disk, yielding uniform $C^1$-bounds without bubbling.

Let $(M, \omega)$ be a symplectic manifold with smooth $\omega$-tame almost complex structure $J$, and let $K \subset M$ be a compact subset. Denote by $B_r(0) = \{z \in \mathbb C : |z| < r\}$ the open Euclidean disk of radius $r > 0$.

There exist constants $\hbar = \hbar(K, \omega, J) > 0$ and $C = C(K, \omega, J) > 0$ such that for every $r > 0$ and every smooth $J$-holomorphic map $u : B_r(0) \to K \subset M$, if the disk energy satisfies

$$
E\bigl(u; B_r(0)\bigr) = \frac{1}{2}\int_{B_r(0)} |du|_J^2\,ds\,dt < \hbar,
$$

then the derivative at the center obeys the **mean-value inequality**

$$
|du(0)|_J^2 \le \frac{C}{r^2} \int_{B_r(0)} |du|_J^2\,ds\,dt.
$$

The hypothesis $E(u; B_r(0)) < \hbar$ is essential: sequences of rescaled rational curves $z \mapsto \lambda z$ on $\mathbb C P^1$ have fixed energy equal to the area of $\mathbb C P^1$ while $|du(0)| \to \infty$, proving that the threshold $\hbar$ cannot exceed the minimal energy of a nonconstant $J$-holomorphic sphere.

## Depends on

- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)

## Proof depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Lemma 4.3.1 (Mean-value inequality for $J$-holomorphic curves).
- J.-C. Sikorav, *Some properties of holomorphic curves in almost complex manifolds*, in *Holomorphic Curves in Symplectic Geometry*, Progr. Math. 117, Birkhäuser, 1994, 165–189, [doi:10.1007/978-3-0348-8508-9_6](https://doi.org/10.1007/978-3-0348-8508-9_6).
