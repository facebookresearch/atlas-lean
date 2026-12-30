# Homology basis of infinite complex projective space

Let $E$ be a [homotopy commutative ring spectrum](../../stable-homotopy-theory/homotopy-ring-spectra.md) with a [complex orientation](../complex-orientation.md) $x_E$. Put $X=\mathbb{CP}^\infty$ and $R=\pi_*(E)$. Use unreduced [homology](../../stable-homotopy-theory/generalized-homology.md) and cohomology of $X$, so $x_E^0=1$. Write $\langle u,z\rangle\in R_{q-p}$ for the Kronecker pairing of $u\in E^p(X)$ with $z\in E_q(X)$, given by evaluating $u$ on the space factor and multiplying the two $E$ factors.

Ravenel states that $E_*(X)$ is [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) over $R$ on the classes $\beta_j^E\in E_{2j}(X)$ dual to the powers of $x_E$. In this description the duality condition is, for $j,k\geq 0$,

$$
\langle x_E^k,\beta_j^E\rangle=
\begin{cases}
1 & k=j,\\
0 & k\ne j.
\end{cases}
$$

The basis assertion in degree $q\in\mathbb Z$ reads

$$
E_q(X)=\bigoplus_{j\geq 0} R_{q-2j}\,\beta_j^E.
$$

## Expansion

- Perfectness of the Kronecker pairing for $\mathbb{CP}^n$ with the finite basis $1,x_E,\ldots,x_E^n$ restricted to that space.
- The isomorphism $\operatorname{colim}_n E_q(\mathbb{CP}^n)\cong E_q(X)$ induced by the inclusions for every $q\in\mathbb Z$.

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md): the power basis and its restriction maps.
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md): duality for the suspension spectra of the finite stages with disjoint basepoints.

## Sources

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Section 4.1, construction of $\beta_j^E$ before Lemma 4.1.7, p. 107 (not read; unverified).
