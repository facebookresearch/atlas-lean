# Finite-support coordinates in oriented homology of infinite projective space

Let $E$ be a homotopy commutative ring spectrum with a complex orientation
$x_E$. Write $R=\pi_*(E)$, $R_t=\pi_t(E)$ and $X=\mathbb{CP}^\infty$ with
the CW topology. Use unreduced homology and cohomology. Identify the
orientation with its image in $E^2(X)$ and put $x_E^0=1$.
The Kronecker pairing $\langle u,z\rangle\in R_{q-p}$ of $u\in E^p(X)$
with $z\in E_q(X)$ evaluates $u$ on the space factor and multiplies the
two $E$ factors.

The inclusions of finite projective spaces induce an isomorphism

$$
\operatorname{colim}_{n} E_q(\mathbb{CP}^n)\longrightarrow E_q(X)
\qquad(q\in\mathbb Z).
$$

The graded $R$-module $E_*(X)$ is free on classes
$\beta_j^E\in E_{2j}(X)$, for $j\geq 0$, characterized by

$$
\langle x_E^k,\beta_j^E\rangle=
\begin{cases}
1 & k=j,\\
0 & k\ne j
\end{cases}
\qquad(k\geq 0).
$$

Each $\beta_j^E$ lies in the image of $E_{2j}(\mathbb{CP}^j)\to E_{2j}(X)$
under the standard inclusion. In every integer degree $q$,

$$
E_q(X)=\bigoplus_{j\geq 0} R_{q-2j}\,\beta_j^E.
$$

The coefficient of $\beta_j^E$ in $z$ is $\langle x_E^j,z\rangle$.
Only finitely many coefficients of each class are nonzero, even if $R$
is nonzero in arbitrarily negative degrees. No parity restriction on
$R$ is needed.

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md): use a disjoint basepoint.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)

## Proof depends on

- [Finite projective skeleta have compatible dual homology bases](finite-projective-skeleta-have-compatible-dual-homology-bases.md): the finite-stage classes and inclusion maps.
- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md): powers above the top power restrict to zero.
- [Sequential and symmetric models of spectra](../../stable-homotopy-theory/sequential-spectrum-comparison.md)
- [Smash product of based spaces](../../stable-homotopy-theory/smash-product-of-based-spaces.md)
- [CW product topology](../../stable-homotopy-theory/cw-product-topology.md)

## Expansion

Account for both representatives and homotopies in the comparison with
the finite stages. Determine the support of the resulting coordinates.

## Sources

The colimit and basis statements are derived here. The reference is for
the notation $\beta_j^E$.

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Section 4.1, construction of $\beta_j^E$ before Lemma 4.1.7, p. 107 (not read; unverified).
