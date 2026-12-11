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
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/).
  Typed from the page images of the Numdam scan (its text layer is garbled), at the printed page numbers:
    - p. 11, §1.1: « On désigne par $\mathfrak{H}$ le demi-plan de Poincaré, et par $\mathfrak{H}^*$ la réunion de $\mathfrak{H}$ et des pointes de $G$. Le quotient $G\backslash\mathfrak{H}^*$ de $\mathfrak{H}^*$ par l'action de $G$ est une surface de Riemann compacte $X_{G,\mathbb{C}}$. »; §1.2: « On désigne par $\Gamma_0(N)$ le sous-groupe du groupe $\mathrm{SL}(2,\mathbb{Z})$ formé des matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ telles que $c \equiv 0 \pmod{N}$, et par $X_{N,\mathbb{C}}$ la surface de Riemann correspondante. Le corps des fonctions de $X_{N,\mathbb{C}}$ est $\mathbb{C}(j,j_N)$, où $j(z)$ est la fonction invariant modulaire, et $j_N(z) = j(Nz)$. » and « La courbe $X_{N,\mathbb{C}}$ projective et lisse sur $\mathbb{C}$ s'obtient donc par extension des scalaires à partir de la normalisée projective sur $\mathbb{Q}$ de la courbe plane définie par : $\Phi_N(X,Y) = 0$. »
    - p. 12: « On désigne par $X_N$, et on appelle courbe modulaire de niveau $N$ cette normalisée ; c'est l'unique courbe projective et lisse sur $\mathbb{Q}$ dont le corps des fonctions est $\mathbb{Q}(j,j_N)$. »; « On dira qu'un $\mathbb{Z}$-schéma $\mathcal{X}_N$, plat et surjectif sur $\mathbb{Z}$, est un $\mathbb{Z}$-modèle de $X_N$, si la fibre générique de $\mathcal{X}_N$ est isomorphe à $X_N$. »; « Les images des points $z = 0$, $z = i\infty$ de $\mathfrak{H}^*$ dans $X_N$ sont des points $P_1$ et $P_N$ rationnels sur $\mathbb{Q}$ ([15, 2.1]). »; « Lorsque $X_N$ est une courbe de genre 1, on dira que $X_N$, munie de la structure de courbe elliptique (c'est-à-dire de variété abélienne de dimension 1) d'élément neutre $P_N$, est la courbe modulaire elliptique de niveau $N$. »; §1.3: « Désignons par $p_0(N)$ le genre de $X_N$. » and « On désigne par $\mathfrak{M}_k$ l'ensemble des entiers $N$ tels que $p_0(N) = k$. »
    - p. 13: « $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$ »; Proposition 1.4.1: « Il existe un $\mathbb{Z}$-modèle normal de $X_N$ projectif sur $\mathbb{Z}$ et lisse sur $\mathbb{Z}[\frac{1}{N}]$. »
    - p. 15, §2.1: « On désigne par $\langle G,2\rangle$ (resp. $\langle G,2\rangle_0$) l'espace des formes modulaires (resp. des formes paraboliques) de poids 2 sur $G$ »; (2.1.0): « $f(z) = \sum_{n=0}^{\infty} a_n.\exp(2\pi i n z)$ »; Définition 2.1.1: « La série de Fourier (2.1.0) est appelée série de Fourier de $f$. On appelle série de Dirichlet de $f$ la série : $D(s) = \sum_{n=1}^{\infty} a_n.n^{-s}$. On dit que la série de Fourier, ou la série de Dirichlet de $f$ est normalisée si $a_1 = 1$. »
    - p. 16: « Lorsque $N \in \mathfrak{M}_1$, l'espace vectoriel $\langle\Gamma_0(N),2\rangle_0$ est de dimension 1 sur $\mathbb{C}$, et toute forme parabolique $f$ non nulle est vecteur propre de $T(n)$ pour tout $n$. »; Proposition 2.1.3: « Soit $N \in \mathfrak{M}_1$, et soit $f \in \langle\Gamma_0(N),2\rangle_0$ la forme parabolique normalisée associée. Alors la série de Dirichlet de $f$ admet un produit eulérien (2.1.3.1) $D(s) = \prod_{p \text{ premier}} (1-\lambda(p).p^{-s}+\varepsilon'(p).p^{1-2s})^{-1}$ où $\varepsilon'(p) = 0$ si $p$ divise $N$, $\varepsilon'(p) = 1$ sinon, et où $\lambda(p)$ est la valeur propre de l'action de $T(p)$ sur $f$ : $f|T(p) = \lambda(p).f$. »; §2.2: « Soit $X$ une courbe projective et lisse définie sur $\mathbb{Q}$. S'il existe un $\mathbb{Z}$-modèle $\mathcal{X}$ de $X$ dont la fibre en $p$ est lisse, la fonction zêta de la fibre en $p$ s'écrit : $Z(\mathcal{X}_p,u) = P(u).(1-u)^{-1}.(1-pu)^{-1}$. On pose alors : $L_p(X,s) = P(p^{-s})$, et $L(X,s) = \prod L_p(X,s)$, le produit portant sur tous les $p$ vérifiant les conditions précédentes. »
    - pp. 16–17: « Lorsque $X$ est une courbe elliptique définie sur $\mathbb{Q}$, on définit également des facteurs locaux en $p$ lorsque $X$ a mauvaise réduction en $p$. Pour cela, soit $\mathcal{X}$ le modèle de Néron (au sens faible [20]) de $X$. Si $X$ a mauvaise réduction en $p$, la fibre de $\mathcal{X}$ en $p$ est : soit isomorphe sur $\mathbb{F}_p$ à une extension du groupe multiplicatif par un groupe fini, et on pose : $L_p(X,s) = (1-p^{-s})^{-1}$ ; soit isomorphe sur $\mathbb{F}_{p^2}$, et non sur $\mathbb{F}_p$, à une telle extension et on pose : $L_p(X,s) = (1+p^{-s})^{-1}$ ; soit enfin isomorphe à une extension du groupe additif par un groupe fini et on pose : $L_p(X,s) = 1$. La fonction L de X est le produit des facteurs locaux $L_p$ pour tout $p$ premier. En particulier, lorsqu'on parlera de la fonction L d'une courbe modulaire elliptique, il s'agira toujours de la fonction de la courbe considérée comme courbe elliptique. »
    - p. 17: « Le résultat suivant est dû à Eichler [8] et a été généralisé par Shimura [31, 32] : » Proposition 2.2.1: « Le facteur local de la fonction L de la courbe modulaire $X_N$ en $p$ premier de bonne réduction est donné par : (2.2.1.1) $L_p(X_N,s) = (\det(1-T(p).p^{-s}+p^{1-2s}))^{-1}$. »; « Il résulte de (1.4.1) que cette proposition s'applique pour tout $p$ ne divisant pas $N$. Lorsque $N \in \mathfrak{M}_1$, les nombres premiers $p$ de mauvaise réduction sont exactement les diviseurs premiers de $N$, d'après (1.4.2). Comparant dans ce dernier cas (2.2.1.1) et (2.1.3.1), on obtient : » Proposition 2.2.2: « Soit $N \in \mathfrak{M}_1$, et soit $p$ un nombre premier ne divisant pas $N$. Alors le facteur local en $p$ de la fonction L de la courbe modulaire elliptique $X_N$ coïncide avec celui de la série de Dirichlet normalisée associée à $\Gamma_0(N)$. »
    - p. 18, Théorème 2.2.3: « Soit $N \in \mathfrak{M}_1$. La fonction L de la courbe modulaire elliptique $X_N$ coïncide avec la série de Dirichlet normalisée associée à $\Gamma_0(N)$. »; « La proposition (2.2.2) montre qu'il suffit de vérifier que les facteurs locaux des deux séries en question coïncident en $p$, pour $p$ divisant $N$. Cette vérification sera faite en (4.3.4), en utilisant les résultats de (4.2.4) et (3.1.3). »
    - p. 28, §3.1: « Dans ce paragraphe, on désigne par $\eta(z)$ la forme modulaire de Dedekind $\eta(z) = q^{1/24}.\prod_{n=1}^{\infty}(1-q^n) = \Delta(z)^{1/24}$ où $q = \exp(2\pi i z)$. »
    - p. 30: « On déduit de la proposition (3.1.1) : Corollaire : Les formes paraboliques normalisées associées à $\Gamma_0(N)$, pour $N = 11, 14, 15, 20, 24, 27, 32, 36$ sont données par le tableau (3.1.2) », whose row $24$ is $\eta(2z)\eta(4z)\eta(6z)\eta(12z)$; « On en déduit les développements suivants de la forme parabolique normalisée : », whose row $24$ is $q - q^3 - 2q^5 + q^9 + 4q^{11} - 2q^{13} + O(q^{14})$.
    - p. 31: « On en déduit enfin, pour chacune de ces huit valeurs de $N$, les valeurs propres des opérateurs de Hecke $T(p)$, pour $p$ divisant $N$. Ce sont les coefficients $a_p$ de la série de Fourier de la forme parabolique normalisée, d'après (2.1.2). »; the table (3.1.3), with $N = p_1^{n_1}.p_2^{n_2}$, $p_1 < p_2$, gives for $N = 24$: $\lambda(p_1) = 0$, $\lambda(p_2) = -1$; « On a ainsi entièrement déterminé les facteurs locaux de la série de Dirichlet associée à $\Gamma_0(N)$, pour $p$ divisant $N$, $N \in \mathfrak{M}_1$ (cf. (2.1.3)). Il suffira de vérifier en (4.3.4) que ces facteurs locaux coïncident avec ceux de la série L de la courbe modulaire elliptique $X_N$ pour terminer la démonstration du théorème (2.2.3). »
    - p. 42, §4.2: « Soit $X$ une courbe elliptique, définie sur $\mathbb{Q}$ par une équation de la forme : (4.2.0) $y^2z+\lambda xyz+\mu yz^2 = x^3+\alpha x^2z+\beta xz^2+\gamma z^3$, où $\lambda,\mu,\alpha,\beta,\gamma \in \mathbb{Z}$, l'élément neutre de la loi de groupe étant le point $(0,1,0)$. Considérons l'ensemble des équations (4.2.0), à coefficients entiers, et qui définissent sur $\mathbb{Q}$ une courbe isomorphe sur $\mathbb{Q}$ à la courbe $X$. On définit une relation de préordre sur cet ensemble, en associant à chaque équation la valeur absolue de son discriminant ([20], p. 95), et en prenant l'image réciproque de la relation d'ordre naturelle sur $\mathbb{N}$. »
    - p. 43, Définition 4.2.1: « Une équation de la forme (4.2.0), à coefficients entiers, et définissant sur $\mathbb{Q}$ une courbe isomorphe à $X$ est dite minimale et elle est minimale pour la relation de préordre ainsi définie. »; « Partant des équations données par Fricke dans [9] pour la courbe $F_N$ (cf. (4.1)), on a calculé pour chacune des douze courbes modulaires elliptiques une équation minimale. Les coefficients de cette dernière, sous la forme (4.2.0), sont donnés par le tableau (4.2.6). »
    - p. 45, the table (4.2.6) « Équation minimale », column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$.
    - p. 46, (4.3.4): « On vérifie de même, à l'aide des équations (4.2.6), que les facteurs locaux de la fonction L de la courbe modulaire elliptique $X_N$, aux nombres premiers $p$ divisant $N$ (cf. (2.2)), coïncident avec les facteurs locaux correspondants de la série de Dirichlet associée à $\Gamma_0(N)$ tels qu'ils ont été déterminés en (3.1.3). On termine ainsi la démonstration du théorème (2.2.3). »
