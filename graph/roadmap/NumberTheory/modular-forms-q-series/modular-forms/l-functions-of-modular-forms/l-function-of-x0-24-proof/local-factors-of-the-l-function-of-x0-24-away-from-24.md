# Local factors of the $L$-function of $X_0(24)$ at primes not dividing $24$

Let $j$ be the modular invariant and $j_{24}(z) = j(24z)$, and let $X_0(24)$ be the modular curve of level $24$: the
unique projective smooth curve over $\mathbb{Q}$ whose function field is $\mathbb{Q}(j, j_{24})$. Let $f$ be the element of
the space of [cusp forms](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for
[$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) whose first Fourier
coefficient is $1$, and for a prime $p$ let $\lambda(p)$ be the eigenvalue of the
[Hecke operator $T(p)$](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
on $f$: $f \mid T(p) = \lambda(p) f$.

Then for every prime $p$ not dividing $24$, $X_0(24)$ has a $\mathbb{Z}$-model $\mathcal{X}$ (a flat $\mathbb{Z}$-scheme,
surjective over $\mathbb{Z}$, whose generic fibre is isomorphic to $X_0(24)$) whose fibre $\mathcal{X}_p$ at $p$ is smooth, and,
writing the zeta function of $\mathcal{X}_p$ as $Z(\mathcal{X}_p, u) = P(u)(1 - u)^{-1}(1 - pu)^{-1}$, the local factor
$L_p(X_0(24), s) = P(p^{-s})^{-1}$ of the $L$-function of $X_0(24)$ at $p$ is

$$L_p(X_0(24), s) = \bigl(1 - \lambda(p) p^{-s} + p^{1 - 2s}\bigr)^{-1},$$

the factor at $p$ of the Euler product of the Dirichlet series $\sum_{n \ge 1} a_n(f) n^{-s}$ of $f$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for the weight-two cusp forms on $\Gamma_0(24)$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T(p)$

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the Eichler–Shimura relation for $X_0(N)$ at a prime not dividing $N$ (Darmon, Diamond and Taylor, Theorem 1.29), as the
  planned page "Eichler–Shimura relation for $X_0(N)$" will state it, giving Ligozat's Proposition 2.2.1 (p. 17) for
  $N = 24$, with its local factor $\bigl(\det(1 - T(p) p^{-s} + p^{1 - 2s})\bigr)^{-1}$ on the space of weight-two cusp forms on $\Gamma_0(24)$;
- the smooth model of $X_N$ over $\mathbb{Z}[1/N]$ of Igusa that Ligozat recalls as Proposition 1.4.1 (p. 13);
- the comparison with the Euler product of
  [Hecke relations and Euler product of a weight-two newform on $\Gamma_0(N)$](../hecke-relations-and-euler-product-of-a-weight-two-newform.md),
  through [Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new](weight-two-cusp-forms-on-gamma0-24.md),
  as Ligozat compares (2.2.1.1) with (2.1.3.1) (p. 17).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 (« c'est l'unique courbe projective et lisse sur $\mathbb{Q}$ dont le corps des fonctions est $\mathbb{Q}(j,j_N)$ » and « On dira qu'un $\mathbb{Z}$-schéma $\mathcal{X}_N$, plat et surjectif sur $\mathbb{Z}$, est un $\mathbb{Z}$-modèle de $X_N$, si la fibre générique de $\mathcal{X}_N$ est isomorphe à $X_N$. »);
  p. 13, Proposition 1.4.1 (Igusa: « Il existe un $\mathbb{Z}$-modèle normal de $X_N$ projectif sur $\mathbb{Z}$ et lisse sur $\mathbb{Z}[\frac{1}{N}]$. »);
  p. 16, §2.2 (the zeta function $Z(\mathcal{X}_p,u) = P(u).(1-u)^{-1}.(1-pu)^{-1}$ of a smooth fibre);
  p. 17, Proposition 2.2.1 (« Le facteur local de la fonction L de la courbe modulaire $X_N$ en $p$ premier de bonne réduction est donné par : (2.2.1.1) $L_p(X_N,s) = (\det(1-T(p).p^{-s}+p^{1-2s}))^{-1}$. ») and Proposition 2.2.2 (« Soit $N \in \mathfrak{M}_1$, et soit $p$ un nombre premier ne divisant pas $N$. Alors le facteur local en $p$ de la fonction L de la courbe modulaire elliptique $X_N$ coïncide avec celui de la série de Dirichlet normalisée associée à $\Gamma_0(N)$. »);
  p. 16, Proposition 2.1.3, (2.1.3.1).
