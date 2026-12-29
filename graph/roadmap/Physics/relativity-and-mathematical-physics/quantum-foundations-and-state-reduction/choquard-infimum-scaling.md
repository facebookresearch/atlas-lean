# Mass scaling of the Choquard infimum

For every real $N>0$, the map

$$
 (T_Nu)(x)=N^2u(Nx),\qquad x\in\mathbb R^3,
$$

is a bijection from the unit-mass constraint to the mass-$N$ constraint in
$H^1(\mathbb R^3;\mathbb C)$. Mass is squared $L^2$ norm. Each term of the
Choquard energy, the squared $L^2$ norm of the weak gradient and the
Newtonian interaction of the density $|u|^2$ with itself, is multiplied by
$N^3$. For the constrained infimum this gives

$$
e(N)=N^3 e(1).
$$

## Depends on

- [Choquard energy at fixed mass](choquard-energy.md)

## Proof depends on

- [Weak derivative](../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): test the derivative of the dilated function.
- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): use the dilation in each integration variable.

## Expansion

Source check: verify the mass convention before applying the dilation to the variational problem.

## Sources

- Variational problem: E. Lenzmann, *Uniqueness of ground states for pseudorelativistic Hartree equations*, Analysis & PDE 2 (2009), §3, (3.4)–(3.5) (not read; unverified). The scaling is the homogeneity of the two terms, not an additional assertion attributed to Proposition 1.
