# Finite projective skeleta have compatible dual homology bases

Let $E$ be a homotopy commutative ring spectrum with a complex orientation
$x_E$. Write $R_t=\pi_t(E)$ and $R=\pi_*(E)$. For $n\geq 0$ let
$X_n=\mathbb{CP}^n$ and let $x_n\in E^2(X_n)$ be the restriction of
$x_E$ in unreduced cohomology. Use unreduced homology as well. Thus
$x_n^0=1$ and $E^p(*)=R_{-p}$.
The Kronecker pairing of $u\in E^p(X_n)$ with $z\in E_q(X_n)$ takes
values in $R_{q-p}$: evaluate $u$ on the space factor and multiply the
two $E$ factors.

This pairing is perfect in the graded sense. For every $q\in\mathbb Z$
the coordinate map

$$
E_q(X_n)\longrightarrow\bigoplus_{j=0}^n R_{q-2j},\qquad
z\longmapsto\bigl(\langle x_n^j,z\rangle\bigr)_{j=0}^n
$$

is an isomorphism. The homogeneous $R$-basis $\beta_{n,j}^E\in E_{2j}(X_n)$
dual to $1,x_n,\ldots,x_n^n$ is characterized by

$$
\langle x_n^k,\beta_{n,j}^E\rangle=\delta_{kj}\qquad (0\leq k,j\leq n),
$$

where $\delta_{kj}$ is the unit for $k=j$ and zero otherwise.
The standard inclusion $i_n:X_n\hookrightarrow X_{n+1}$ satisfies
$(i_n)_*\beta_{n,j}^E=\beta_{n+1,j}^E$ for $0\leq j\leq n$.
At $n=0$ the sole basis element is dual to $1$. No vanishing in odd
or negative coefficient degrees is required.

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [Generalized Cohomology Theory](../../../not-yet-classified/eilenberg-steenrod/generalized-cohomology-theory.md): contravariance in the space.
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md): use a disjoint basepoint.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md): the power basis and its restriction maps.
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md)
- [Stable equivalences of sequential spectra](../../homotopy-theory/stable-equivalence-spectra.md)
- [Sequential and symmetric models of spectra](../../stable-homotopy-theory/sequential-spectrum-comparison.md)

## Expansion

Identify the coordinates obtained by finite duality with evaluation on
the powers of the orientation, and track restriction of the top power.

## Sources

The pairing and compatibility statements are derived here.
