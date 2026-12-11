# Genus formula for $X_0(N)$

Let $N$ be a positive integer, and let $X_0(N)$ be the compact Riemann surface $\mathfrak{H}^*/\Gamma_0(N)$: the
quotient of $\mathfrak{H}^* = \mathfrak{H} \cup \mathbb{P}^1(\mathbb{Q})$, the union of the upper half-plane and the cusps,
by the [congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md), with its usual complex structure, that of the
[modular curve](modular-curve-of-a-group-of-level-n.md) $X_{\Gamma_0(N)}$. Its
[genus](../../../../AlgebraicGeometry/algebraic-curves/jacobians-of-compact-riemann-surfaces/genus.md) $g_0(N)$ is

$$g_0(N) = 1 + \frac{\mu}{12} - \frac{\nu_2}{4} - \frac{\nu_3}{3} - \frac{\nu_\infty}{2},$$

where $p$ runs over the primes dividing $N$, an empty product is $1$, and

$$\mu = N \prod_{p \mid N} \Bigl(1 + \frac{1}{p}\Bigr), \qquad \nu_\infty = \sum_{d \mid N,\ d > 0} \varphi\bigl(\gcd(d, N/d)\bigr),$$

$$\nu_2 = \begin{cases} 0 & \text{if } 4 \mid N, \\ \prod_{p \mid N} \Bigl(1 + \bigl(\tfrac{-1}{p}\bigr)\Bigr) & \text{otherwise,} \end{cases} \qquad \nu_3 = \begin{cases} 0 & \text{if } 9 \mid N, \\ \prod_{p \mid N} \Bigl(1 + \bigl(\tfrac{-3}{p}\bigr)\Bigr) & \text{otherwise.} \end{cases}$$

Here $\varphi$ is Euler's function, and $\bigl(\tfrac{a}{p}\bigr)$ is the Legendre symbol for an odd prime $p$ and the
Kronecker symbol at $p = 2$: $\bigl(\tfrac{-1}{2}\bigr) = 0$ and $\bigl(\tfrac{-3}{2}\bigr) = -1$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](modular-curve-of-a-group-of-level-n.md), for the compact Riemann surface $\mathfrak{H}^*/\Gamma_0(N)$
- [Genus of a compact Riemann surface](../../../../AlgebraicGeometry/algebraic-curves/jacobians-of-compact-riemann-surfaces/genus.md), for $g_0(N)$

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the Riemann–Hurwitz formula for the covering of compact Riemann surfaces that a subgroup of finite index $n$
  induces, $2p_{G'} - 2 = n(2p_G - 2) + \sum_{P} (e_P - 1)$, with the ramification index $e_P$ the index of the
  stabilizers (Ligozat, §1.1, p. 11), applied to the covering $\mathfrak{H}^*/\Gamma_0(N) \to \mathfrak{H}^*/\mathrm{SL}_2(\mathbb{Z})$,
  whose consideration gives the formula (Ligozat, §1.3, p. 12; Darmon, Exercise 3, pp. 26–27), and the genus $0$ of
  $\mathfrak{H}^*/\mathrm{SL}_2(\mathbb{Z})$ ($1 \in \mathfrak{M}_0$, Ligozat, p. 13);
- the ramification of that covering: unramified away from the points above $i$, $\rho = e^{2\pi i/3}$ and $\infty$, and
  above them described by the fixed points and orbits of the stabilizers acting on $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$
  (Darmon, Exercise 3 (a)–(e), p. 26);
- the counts behind the formula: the degree $\mu$ of the covering, the numbers $\nu_2$ and $\nu_3$ of elliptic points of
  $\Gamma_0(N)$ of orders $2$ and $3$, and the number $\nu_\infty$ of its cusps, with the values above.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/).
  Typed from the page images of the Numdam scan, at the printed page numbers:
    - p. 11, §1.1: « Le quotient $G\backslash\mathfrak{H}^*$ de $\mathfrak{H}^*$ par l'action de $G$ est une surface de Riemann compacte $X_{G,\mathbb{C}}$. »; « Si $p_G$, $p_{G'}$ désignent les genres de $X_{G,\mathbb{C}}$, $X_{G',\mathbb{C}}$, la formule de Riemann-Hurwitz s'écrit : $2p_{G'}-2 = n(2p_G-2) + \sum_{P \in X_{G',\mathbb{C}}} (e_P-1)$. »; §1.2: « On désigne par $\Gamma_0(N)$ le sous-groupe du groupe $\mathrm{SL}(2,\mathbb{Z})$ formé des matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ telles que $c \equiv 0 \pmod{N}$, et par $X_{N,\mathbb{C}}$ la surface de Riemann correspondante. »
    - p. 12, §1.3: « Désignons par $p_0(N)$ le genre de $X_N$. La considération du revêtement associé à l'inclusion canonique de $\Gamma_0(N)$ dans $\mathrm{SL}(2,\mathbb{Z})$ permet de calculer $p_0(N)$ en fonction de $N$ [32, 27, 12]. On obtient : $p_0(N) = 1 + \frac{\mu_0}{12} - \frac{\nu_2}{4} - \frac{\nu_3}{3} - \frac{\nu_\infty}{2}$ », with $\mu_0 = N.\prod_{p \mid N}(1+\frac{1}{p})$, $\nu_2 = 0$ « si $N \equiv 0 \pmod{4}$ », $\prod_{p \mid N}(1+(\frac{-1}{p}))$ « sinon », $\nu_3 = 0$ « si $N \equiv 0 \pmod{9}$ », $\prod_{p \mid N}(1+(\frac{-3}{p}))$ « sinon », and $\nu_\infty = \sum_{d \mid N,\, d>0} \varphi((d,N/d))$; « Dans ces formules $(\frac{-}{p})$ désigne le symbole de Legendre, $(d,N/d)$ le pgcd de $d$ et $N/d$, et $\varphi$ la fonction d'Euler. »
    - p. 13: « $\mathfrak{M}_0 = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25\}$ », « $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$ », where $\mathfrak{M}_k$ is the set of $N$ with $p_0(N) = k$ (p. 12).
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Exercise 3, pp. 26–27 (the covering $\pi \colon \mathcal{H}^*/\Gamma_0(N) \to \mathcal{H}^*/\Gamma$,
  $\Gamma = \mathbf{SL}_2(\mathbb{Z})$, with "(f) Using the Riemann-Hurwitz formula, give a formula for the genus of
  $X_0(N)$ (and hence, the dimension of $S_2(N)$) in terms of the orbit decompositions of $\mathbb{P}_1(\mathbb{Z}/N\mathbb{Z})$
  under the actions of the three cyclic groups $\Gamma_i$, $\Gamma_\rho$, and $\Gamma_\infty$.").
