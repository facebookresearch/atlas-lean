# Dimension of the weight-two cusp forms on $\Gamma_0(N)$

Let $N$ be a positive integer and $S_2(\Gamma_0(N))$ the complex vector space of
[cusp forms](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for the
[congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Then

$$\dim_{\mathbb{C}} S_2(\Gamma_0(N)) = g_0(N),$$

the genus of the compact Riemann surface $X_0(N) = \mathfrak{H}^*/\Gamma_0(N)$ of the
[genus formula for $X_0(N)$](../modular-curves-and-hecke-operators-of-level-n/genus-formula-for-x0-n.md).

## Depends on

- [Cusp form](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(N))$
- [Congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Genus formula for $X_0(N)$](../modular-curves-and-hecke-operators-of-level-n/genus-formula-for-x0-n.md), for $X_0(N)$ and its genus $g_0(N)$

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the isomorphism $f \mapsto f(z)\,dz$ of $S_2(\Gamma_0(N))$ onto the space of holomorphic differentials, the differentials
  of the first kind, on $X_0(N)$ (Ligozat, p. 15; Darmon, p. 14, (2.4)), as in
  [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/cusp-forms-as-one-forms-on-the-modular-jacobian.md);
- the dimension of the space of holomorphic differentials on a compact Riemann surface, which is its genus, by the
  Riemann–Roch theorem (Darmon, p. 14).

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: p. 14 ("Denote by $S_2(N) := S_2(\Gamma_0(N))$ the space of cusp forms of weight 2 on
  $\Gamma_0(N)$."; "The assignment which to $f \in S_2(N)$ associates the expression (2.4) $\omega_f := 2\pi i f(\tau)d\tau$
  identifies $S_2(N)$ with the space of holomorphic differential forms on $X_0(N)(\mathbb{C})$. Thus, by the
  Riemann-Roch theorem, the space $S_2(N)$ is a finite-dimensional complex vector space of dimension equal to the genus
  of $X_0(N)$.").
- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/),
  typed from the page images of the Numdam scan, at the printed page numbers: p. 15, §2.1 (« On rappelle que
  l'application $f \mapsto f(z)dz$ est un isomorphisme de $\mathbb{C}$-espaces vectoriels de $\langle G,2\rangle_0$ avec
  l'espace des formes différentielles de première espèce sur la surface de Riemann associée à $G$. », with « On désigne
  par $\langle G,2\rangle$ (resp. $\langle G,2\rangle_0$) l'espace des formes modulaires (resp. des formes paraboliques)
  de poids 2 sur $G$ »).
