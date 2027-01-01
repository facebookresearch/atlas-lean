# Longitudinal dispersion cubic and mode amplitudes

In the [linearized fluid at rest](plane-wave-equations-for-a-compressible-fluid.md)
take a real wave vector $\mathbf k$ of length $k > 0$. A longitudinal mode
has no transverse velocity, so $v=0$. Write $a,w,e$ for its scaled density,
longitudinal velocity and entropy amplitudes. With the equilibrium sound
speed $c$, heat-capacity ratio $\gamma$, thermal diffusivity $D_T$ and
longitudinal viscosity coefficient $b$, set
$X=\omega/(ck)$, $L=\gamma D_T k/c$ and $V=bk/c$.

A complex frequency $\omega$ admits a longitudinal mode if and only if
$X$ solves Farag's rest-frame dispersion relation

$$
F(X,k)=X^3+i(L+V)X^2-(1+LV)X-iL/\gamma=0.
$$

For each root the possible triples are precisely

$$
(a,w,e)=a\bigl(1,X,X^2+iVX-1\bigr),\qquad a\in\mathbb C\setminus\{0\}.
$$

This description applies at every positive wave number, without any
assumption on root multiplicities.

## Depends on

- [Plane-wave equations for a compressible fluid at rest](plane-wave-equations-for-a-compressible-fluid.md)

## Proof depends on

- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Expansion

Check that zero density amplitude forces the whole longitudinal solution
to vanish. Verify the polynomial and the converse reconstruction without
dividing by a frequency or assuming a simple root.

## Sources

See the [dispersion relation and scaling](README.md#sources).
The description of all longitudinal amplitudes is derived here.
