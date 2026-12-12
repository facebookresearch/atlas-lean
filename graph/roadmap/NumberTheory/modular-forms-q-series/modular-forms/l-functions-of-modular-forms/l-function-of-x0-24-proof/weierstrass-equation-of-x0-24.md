# A Weierstrass equation of $X_0(24)$ with origin the cusp $0$

Let $X_0(24)$ be the modular curve of level $24$: the unique projective smooth curve over $\mathbb{Q}$ whose function field
is $\mathbb{Q}(j, j_{24})$, with $j$ the modular invariant and $j_{24}(z) = j(24z)$, whose complex points form the compact
Riemann surface $\Gamma_0(24)\backslash\mathfrak{H}^*$ of the
[congruence subgroup $\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let
$P_1$ and $P_{24}$ be the images in it of the cusps $0$ and $i\infty$, and $\sigma$, $\tau$ Fricke's functions of
[Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md). Let $E \subset \mathbb{P}^2_{\mathbb{Q}}$ be the projective cubic

$$y^2 z = x^3 - x^2 z - 4x z^2 + 4 z^3,$$

with $O = (0 : 1 : 0)$ its point at infinity.

Then $E$ is smooth, and there is an isomorphism $X_0(24) \to E$ over $\mathbb{Q}$ given by $x = \tau + 4$, $y = \sigma$, which
sends $P_1$ to $O$ and $P_{24}$ to the point $(4 : 6 : 1)$. In particular $(X_0(24), P_1)$ is an elliptic curve over
$\mathbb{Q}$ with the Weierstrass equation $y^2 = x^3 - x^2 - 4x + 4$, whose origin $P_1$ is the point at infinity.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$ and its cusps
- [Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md), for $\sigma$ and $\tau$

## Proof depends on

- [Fricke's model of $X_0(24)$ is a model over $\mathbb{Q}$](fricke-model-of-x0-24-is-a-model-over-q.md), for the isomorphism of the normalization of $F_{24}$ with $X_0(24)$
- [Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md), for the values of $\sigma$ and $\tau$ at the cusps
- [The modular curve $X_0(24)$ has genus $1$](genus-of-x0-24.md), for the elliptic curve
- [The cusps $0$ and $i\infty$ give rational points of $X_0(24)$](rationality-of-the-cusps-of-x0-24.md), for the origin $P_1$
- [The discriminant of the equation of $X_0(24)$](discriminant-of-the-equation-of-x0-24.md), for the smoothness of $E$

The rest of its proof is that of the source below: the substitution $\sigma = y$, $\tau = x - 4$ of (4.2.5) (p. 45) carries
$F_{24}$ to the affine part of $E$, and the point at infinity of the Weierstrass equation is the neutral element $(0 : 1 : 0)$
of (4.2.0) (p. 42).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 (the images $P_1$, $P_N$ of the cusps $0$, $i\infty$); p. 41 (for $N = 24$, $\sigma(z) = 6 + O(q)$ and
  $\tau(z) = 12q + O(q^2)$ as $q \to 0$, and $\sigma$, $\tau$ tend to $+\infty$ as $\mathrm{Im}(z) \to 0^+$ on the imaginary
  half-axis); p. 42 (the Corollaire of Lemme 4.1.1, and the equations (4.2.0) with neutral element $(0 : 1 : 0)$); p. 45, the
  passage (4.2.5) to a minimal equation for $N = 24$, $\sigma = y$, $\tau = x - 4$, and the table (4.2.6), column $24$:
  $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$.
