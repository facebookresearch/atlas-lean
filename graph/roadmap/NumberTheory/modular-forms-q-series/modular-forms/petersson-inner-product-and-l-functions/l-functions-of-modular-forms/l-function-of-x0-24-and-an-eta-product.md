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

- [Congruence subgroup $\Gamma_0(N)$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Cusp form](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(24))$

## Proof depends on

- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the Hecke eigenvalues of $f$

The rest of its proof is that of the source below: the local factor at a prime of good reduction, due to
Eichler and generalized by Shimura (Proposition 2.2.1), which, compared with the Euler product (2.1.3.1) of
the Dirichlet series of the normalized cusp form, gives the local factors at the primes not dividing $24$
(Proposition 2.2.2); the eta products of the table (3.1.2), from which the Hecke eigenvalues at the primes
dividing $24$ are read in the table (3.1.3); and the comparison of the local factors at those primes, from
the minimal equations of the table (4.2.6), in (4.3.4).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/).
  Locators, at the printed page numbers:
    - p. 11, §§1.1–1.2: the compact Riemann surface $\Gamma_0(N) \backslash \mathfrak{H}^*$, the group $\Gamma_0(N)$ and the function field $\mathbb{C}(j, j_N)$.
    - p. 12, §§1.2–1.3: the modular curve $X_N$ over $\mathbb{Q}$ with function field $\mathbb{Q}(j, j_N)$; $\mathbb{Z}$-models; the rational point $P_N$, image of the cusp $i\infty$; the elliptic-curve structure with origin $P_N$ in genus $1$; the genus $p_0(N)$ and the sets $\mathfrak{M}_k$.
    - p. 13, §1.3 and Proposition 1.4.1: genus $1$ and $N = 24 \in \mathfrak{M}_1$; a $\mathbb{Z}$-model smooth over $\mathbb{Z}[1/N]$.
    - p. 15, §2.1, (2.1.0) and Définition 2.1.1: weight-$2$ cusp forms, the Fourier and Dirichlet series of $f$ and their normalization $a_1 = 1$.
    - p. 16, Proposition 2.1.3 and §2.2: the dimension $1$ of the space of weight-$2$ cusp forms for $N \in \mathfrak{M}_1$, the Euler product (2.1.3.1), and the local factor at a prime of good reduction from the zeta function of the fibre.
    - pp. 16–17, §2.2: the local factors at the primes of bad reduction, from the Néron model in the weak sense, and the $L$-function as the product of all local factors.
    - p. 17, Propositions 2.2.1 and 2.2.2: the local factor at a prime of good reduction (Eichler, generalized by Shimura) and its agreement with the Dirichlet series at the primes not dividing $N$.
    - p. 18, Théorème 2.2.3: the $L$-function of $X_N$ equals the normalized Dirichlet series for $N \in \mathfrak{M}_1$, with the reduction of its proof to (4.3.4).
    - p. 28, §3.1: the Dedekind eta function.
    - p. 30, table (3.1.2) and the expansions after it: the eta product and the $q$-expansion for $N = 24$.
    - p. 31, table (3.1.3): $\lambda(2) = 0$ and $\lambda(3) = -1$ for $N = 24$.
    - p. 42, §4.2, (4.2.0): the form of the integral equations and their preorder by the absolute value of the discriminant.
    - p. 43, Définition 4.2.1: minimal equations, computed for the twelve curves in the table (4.2.6).
    - p. 45, table (4.2.6): the minimal equation's coefficients for $N = 24$.
    - p. 46, (4.3.4): the agreement of the local factors at the primes dividing $N$, which ends the proof of Théorème 2.2.3.
