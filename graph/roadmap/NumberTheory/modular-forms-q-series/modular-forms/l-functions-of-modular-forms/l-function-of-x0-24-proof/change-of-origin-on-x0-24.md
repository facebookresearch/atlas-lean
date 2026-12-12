# Changing the origin of $X_0(24)$ from $P_1$ to $P_{24}$

Let $X_0(24)$ be the modular curve of level $24$: the unique projective smooth curve over $\mathbb{Q}$ whose function field
is $\mathbb{Q}(j, j_{24})$, with $j$ the modular invariant and $j_{24}(z) = j(24z)$, and $P_1$, $P_{24}$ the images in it of
the cusps $0$ and $i\infty$ of
[$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Give $X_0(24)$ the group
law of the elliptic curve $(X_0(24), P_1)$ of
[A Weierstrass equation of $X_0(24)$ with origin the cusp $0$](weierstrass-equation-of-x0-24.md).

Then the point $P_{24} - P_1$, that is $P_{24} = (4, 6)$ in that group, has order $4$, and translation by it,
$P \mapsto P + P_{24}$, is an automorphism of the curve $X_0(24)$ over $\mathbb{Q}$ that sends $P_1$ to $P_{24}$. So it
identifies the elliptic curve $(X_0(24), P_1)$ with the elliptic curve $(X_0(24), P_{24})$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for the cusps of $\Gamma_0(24)$
- [A Weierstrass equation of $X_0(24)$ with origin the cusp $0$](weierstrass-equation-of-x0-24.md), for the group law with origin $P_1$

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links:

- translation by a rational point of an elliptic curve over a field $k$ is an automorphism over $k$ of the underlying curve,
  carrying the origin to that point;
- the order $4$ of $P_{24} - P_1$ (table (3.3.1), p. 40), with the rationality of $P_1$ and $P_{24}$ (p. 12), as in
  [The cusps $0$ and $i\infty$ give rational points of $X_0(24)$](rationality-of-the-cusps-of-x0-24.md).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 (the rational points $P_1$, $P_N$; for $X_N$ of genus $1$, the modular elliptic curve of level $N$ is $X_N$ with
  neutral element $P_N$); p. 40, the table (3.3.1) of the order of $P_1 - P_N$ for $N \in \mathfrak{M}_1 \cup \mathfrak{M}_2$,
  column $24$: $4$.
