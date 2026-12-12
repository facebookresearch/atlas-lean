# The $L$-function of the modular curve $X_0(24)$ and the eta product $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$

Let $j$ be the modular invariant, $j_{24}(z) = j(24z)$, and $\mathfrak{H}^*$ the union of the upper
half-plane $\mathfrak{H}$ and the cusps of $\Gamma_0(24)$. The **modular curve** $X_0(24)$ is the unique
projective smooth curve over $\mathbb{Q}$ whose function field is $\mathbb{Q}(j, j_{24})$; extending its
scalars to $\mathbb{C}$ gives the compact Riemann surface $\Gamma_0(24) \backslash \mathfrak{H}^*$. It has
genus $1$, and the image $P_{24}$ of the cusp $i\infty$ is a rational point. With origin $P_{24}$,
$X_0(24)$ is an elliptic curve over $\mathbb{Q}$, and

$$y^2 = x^3 - x^2 - 4x + 4$$

is a minimal equation of it: among the equations $y^2 + \lambda xy + \mu y = x^3 + \alpha x^2 + \beta x + \gamma$
with $\lambda, \mu, \alpha, \beta, \gamma \in \mathbb{Z}$ and origin the point at infinity that define a curve
isomorphic to it over $\mathbb{Q}$, one whose discriminant has the least absolute value.

The primes of bad reduction of $X_0(24)$ are $2$ and $3$. Its **$L$-function** is the product
$L(X_0(24), s) = \prod_p L_p(X_0(24), s)$ of its local factors over all primes $p$:

- for $p \ne 2, 3$, $X_0(24)$ has a $\mathbb{Z}$-model $\mathcal{X}$ (a flat $\mathbb{Z}$-scheme, surjective
  over $\mathbb{Z}$, whose generic fibre is isomorphic to $X_0(24)$) whose fibre $\mathcal{X}_p$ at $p$ is
  smooth; writing the zeta function of $\mathcal{X}_p$ as $Z(\mathcal{X}_p, u) = P(u)(1 - u)^{-1}(1 - pu)^{-1}$,
  $L_p(X_0(24), s) = P(p^{-s})^{-1}$;
- for $p = 2, 3$, let $\mathcal{X}$ be the Néron model of $X_0(24)$, in the weak sense. If its fibre at $p$
  is isomorphic over $\mathbb{F}_p$ to an extension of the multiplicative group by a finite group,
  $L_p(X_0(24), s) = (1 - p^{-s})^{-1}$; if it is isomorphic to such an extension over $\mathbb{F}_{p^2}$ and
  not over $\mathbb{F}_p$, $L_p(X_0(24), s) = (1 + p^{-s})^{-1}$; if it is isomorphic to an extension of the
  additive group by a finite group, $L_p(X_0(24), s) = 1$.

The space $S_2(\Gamma_0(24))$ of cusp forms of weight $2$ for $\Gamma_0(24)$ has dimension $1$ over
$\mathbb{C}$. Its normalized element, the $f(z) = \sum_{n \ge 1} a_n(f) e^{2 \pi i n z}$ in it with $a_1(f) = 1$,
is

$$f(z) = \eta(2z)\eta(4z)\eta(6z)\eta(12z) = q - q^3 - 2q^5 + q^9 + 4q^{11} - 2q^{13} + O(q^{14}),$$

where $q = e^{2 \pi i z}$ and $\eta(z) = q^{1/24} \prod_{n \ge 1} (1 - q^n)$ is the Dedekind eta function; in
particular $a_2(f) = 0$ and $a_3(f) = -1$. The $L$-function of $X_0(24)$ is the Dirichlet series of $f$:

$$L(X_0(24), s) = \sum_{n \ge 1} a_n(f) n^{-s}.$$

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Cusp form](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(24))$
- [The Dedekind eta function](../dedekind-eta-function-and-eta-products/eta.md), for $\eta$

## Proof depends on

- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the Hecke eigenvalues of $f$
- [Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new](l-function-of-x0-24-proof/weight-two-cusp-forms-on-gamma0-24.md), for the dimension of $S_2(\Gamma_0(24))$
- [The normalized cusp form on $\Gamma_0(24)$ is $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$](l-function-of-x0-24-proof/normalized-cusp-form-on-gamma0-24-is-an-eta-product.md), for $f$
- [Hecke eigenvalues at $2$ and $3$ of the normalized cusp form on $\Gamma_0(24)$](l-function-of-x0-24-proof/hecke-eigenvalues-at-2-and-3-of-the-cusp-form-on-gamma0-24.md), for $a_2(f)$ and $a_3(f)$
- [A minimal equation of the modular curve $X_0(24)$](l-function-of-x0-24-proof/minimal-weierstrass-equation-of-x0-24.md), for the minimal equation
- [Hecke relations and Euler product of a weight-two newform on $\Gamma_0(N)$](hecke-relations-and-euler-product-of-a-weight-two-newform.md), for the Euler product of the Dirichlet series of $f$
- [Local factors of the $L$-function of $X_0(24)$ at primes not dividing $24$](l-function-of-x0-24-proof/local-factors-of-the-l-function-of-x0-24-away-from-24.md), for the factors at $p \ne 2, 3$
- [Local factors of the $L$-function of $X_0(24)$ at $2$ and $3$](l-function-of-x0-24-proof/local-factors-of-the-l-function-of-x0-24-at-2-and-3.md), for the factors at $2$ and $3$

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/),
  read from the page images of the Numdam scan, at the printed page numbers:
    - p. 11, §§1.1–1.2: the compact Riemann surface $G\backslash\mathfrak{H}^*$ of a group $G$, with $\mathfrak{H}^*$ the upper
      half-plane with the cusps of $G$; the group $\Gamma_0(N)$ of matrices of $\mathrm{SL}(2,\mathbb{Z})$ with lower left
      entry divisible by $N$, its Riemann surface $X_{N,\mathbb{C}}$ with function field $\mathbb{C}(j, j_N)$, and
      $X_{N,\mathbb{C}}$ as the extension of scalars of the projective normalization over $\mathbb{Q}$ of the plane curve
      $\Phi_N(X, Y) = 0$.
    - p. 12: the modular curve $X_N$ of level $N$, the unique projective smooth curve over $\mathbb{Q}$ with function field
      $\mathbb{Q}(j, j_N)$; $\mathbb{Z}$-models of $X_N$ (flat surjective $\mathbb{Z}$-schemes with generic fibre $X_N$); the
      images $P_1$, $P_N$ of the cusps $0$, $i\infty$, rational over $\mathbb{Q}$ (citing [15, 2.1]); for $X_N$ of genus $1$,
      the modular elliptic curve of level $N$, with neutral element $P_N$; §1.3, the genus $p_0(N)$ of $X_N$ and the set
      $\mathfrak{M}_k$ of levels of genus $k$.
    - p. 13: the list $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$; Proposition 1.4.1 (Igusa), a normal
      $\mathbb{Z}$-model of $X_N$, projective over $\mathbb{Z}$ and smooth over $\mathbb{Z}[1/N]$.
    - p. 15, §2.1: the spaces $\langle G, 2\rangle$ and $\langle G, 2\rangle_0$ of modular and cusp forms of weight $2$ on $G$;
      the Fourier series (2.1.0) and, in Définition 2.1.1, the Dirichlet series $\sum_{n \ge 1} a_n n^{-s}$ of $f$, called
      normalized when $a_1 = 1$.
    - p. 16: for $N \in \mathfrak{M}_1$, $\langle\Gamma_0(N), 2\rangle_0$ has dimension $1$ over $\mathbb{C}$ and each nonzero
      cusp form in it is an eigenvector of every $T(n)$; Proposition 2.1.3, the Euler product (2.1.3.1)
      $\prod_p (1 - \lambda(p) p^{-s} + \varepsilon'(p) p^{1-2s})^{-1}$ of the Dirichlet series of the normalized cusp form, with
      $\varepsilon'(p) = 0$ for $p \mid N$, $1$ otherwise, and $\lambda(p)$ the eigenvalue of $T(p)$; §2.2, the local factor
      $L_p(X, s) = P(p^{-s})$ of a projective smooth curve over $\mathbb{Q}$ at a prime $p$ where a $\mathbb{Z}$-model has
      smooth fibre, from the zeta function $Z(\mathcal{X}_p, u) = P(u)(1-u)^{-1}(1-pu)^{-1}$.
    - pp. 16–17: for an elliptic curve over $\mathbb{Q}$ with bad reduction at $p$, the local factor from the fibre of its
      Néron model in the weak sense: $(1 - p^{-s})^{-1}$, $(1 + p^{-s})^{-1}$ or $1$ as the fibre is an extension by a finite
      group of the multiplicative group over $\mathbb{F}_p$, of the multiplicative group over $\mathbb{F}_{p^2}$ only, or of
      the additive group; the $L$-function of a modular elliptic curve is that of the curve as an elliptic curve.
    - p. 17: Proposition 2.2.1, credited to Eichler and generalized by Shimura, the local factor
      $(\det(1 - T(p) p^{-s} + p^{1-2s}))^{-1}$ (2.2.1.1) at a prime of good reduction, which by (1.4.1) applies to every
      $p \nmid N$; for $N \in \mathfrak{M}_1$ the primes of bad reduction are the prime divisors of $N$, by (1.4.2); comparing
      (2.2.1.1) with (2.1.3.1), Proposition 2.2.2, the agreement of the local factors at $p \nmid N$.
    - p. 18: Théorème 2.2.3, for $N \in \mathfrak{M}_1$ the $L$-function of $X_N$ is the normalized Dirichlet series of
      $\Gamma_0(N)$; by (2.2.2) it remains to compare the factors at $p \mid N$, done in (4.3.4) with (4.2.4) and (3.1.3).
    - p. 28, §3.1: the Dedekind eta function $\eta(z) = q^{1/24} \prod_{n \ge 1} (1 - q^n)$, $q = e^{2\pi i z}$.
    - p. 30: the Corollaire of Proposition 3.1.1, the normalized cusp forms for eight levels in the table (3.1.2), whose row
      $24$ is $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$, and their expansions, whose row $24$ is
      $q - q^3 - 2q^5 + q^9 + 4q^{11} - 2q^{13} + O(q^{14})$.
    - p. 31: the eigenvalues of $T(p)$ for $p \mid N$, read as the coefficients $a_p$ by (2.1.2), in the table (3.1.3), with
      $N = p_1^{n_1} p_2^{n_2}$, $p_1 < p_2$, giving for $N = 24$ $\lambda(p_1) = 0$, $\lambda(p_2) = -1$; this determines the
      factors at $p \mid N$ of the Dirichlet series, and (4.3.4) completes Théorème 2.2.3.
    - p. 42, §4.2: the equations (4.2.0) of an elliptic curve over $\mathbb{Q}$ with integer coefficients and neutral element
      $(0,1,0)$, preordered by the absolute value of the discriminant (citing [20], p. 95).
    - p. 43: Définition 4.2.1, a minimal equation as one minimal for that preorder; the minimal equations of the twelve
      modular elliptic curves, computed from Fricke's equations [9] and given in the table (4.2.6).
    - p. 45: the table (4.2.6), column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$.
    - p. 46, (4.3.4): the check, with the equations (4.2.6), that the local factors of the $L$-function of $X_N$ at the
      $p \mid N$ agree with those of the Dirichlet series from (3.1.3), completing Théorème 2.2.3.
