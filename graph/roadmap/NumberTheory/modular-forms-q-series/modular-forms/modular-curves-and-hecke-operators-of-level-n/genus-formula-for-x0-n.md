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

Here $\varphi$ is [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-totient.md), and
$\bigl(\tfrac{a}{p}\bigr)$ is the
[Legendre symbol](../../../congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md)
for an odd prime $p$; at $p = 2$ we set $\bigl(\tfrac{-1}{2}\bigr) = 0$ and $\bigl(\tfrac{-3}{2}\bigr) = -1$ (the
Kronecker symbols $\bigl(\tfrac{-4}{2}\bigr)$ and $\bigl(\tfrac{-3}{2}\bigr)$).

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](modular-curve-of-a-group-of-level-n.md), for the compact Riemann surface $\mathfrak{H}^*/\Gamma_0(N)$
- [Genus of a compact Riemann surface](../../../../AlgebraicGeometry/algebraic-curves/jacobians-of-compact-riemann-surfaces/genus.md), for $g_0(N)$
- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-totient.md), for $\varphi$
- [Legendre symbol](../../../congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md), for $\bigl(\tfrac{a}{p}\bigr)$ at odd $p$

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
    - p. 11, §1.1: the quotient $G\backslash\mathfrak{H}^*$ is a compact Riemann surface $X_{G,\mathbb{C}}$, and for a subgroup $G'$ of index $n$ in $G$, with genera $p_G$ and $p_{G'}$, the Riemann–Hurwitz formula reads $2p_{G'}-2 = n(2p_G-2) + \sum_{P \in X_{G',\mathbb{C}}} (e_P-1)$; §1.2: $\Gamma_0(N)$ is the subgroup of $\mathrm{SL}(2,\mathbb{Z})$ of matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $c \equiv 0 \pmod{N}$, with Riemann surface $X_{N,\mathbb{C}}$.
    - p. 12, §1.3: the genus $p_0(N)$ of $X_N$ is computed from the covering given by the inclusion of $\Gamma_0(N)$ in $\mathrm{SL}(2,\mathbb{Z})$ as $p_0(N) = 1 + \frac{\mu_0}{12} - \frac{\nu_2}{4} - \frac{\nu_3}{3} - \frac{\nu_\infty}{2}$, with $\mu_0 = N\prod_{p \mid N}(1+\frac{1}{p})$, $\nu_2 = 0$ when $4 \mid N$ and $\prod_{p \mid N}(1+(\frac{-1}{p}))$ otherwise, $\nu_3 = 0$ when $9 \mid N$ and $\prod_{p \mid N}(1+(\frac{-3}{p}))$ otherwise, and $\nu_\infty = \sum_{d \mid N,\, d>0} \varphi((d,N/d))$, where $(\frac{-}{p})$ is the Legendre symbol, $(d,N/d)$ the gcd and $\varphi$ Euler's function.
    - p. 13: the sets $\mathfrak{M}_0 = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25\}$ and $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$, where $\mathfrak{M}_k$ is the set of $N$ with $p_0(N) = k$ (p. 12).
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Exercise 3, pp. 26–27 (the covering $\pi \colon \mathcal{H}^*/\Gamma_0(N) \to \mathcal{H}^*/\Gamma$,
  $\Gamma = \mathbf{SL}_2(\mathbb{Z})$; part (f) asks for a formula, from the Riemann–Hurwitz formula, for the genus of
  $X_0(N)$, and hence the dimension of $S_2(N)$, in terms of the orbit decompositions of $\mathbb{P}_1(\mathbb{Z}/N\mathbb{Z})$
  under the cyclic groups $\Gamma_i$, $\Gamma_\rho$ and $\Gamma_\infty$).
- W. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, American Mathematical Society,
  2007; author's copy, <https://wstein.org/books/modform/stein-modform.pdf>, cited by its printed page numbers: §4.5,
  pp. 72–73 (the Kronecker symbol: the Legendre symbol at an odd prime, and at $2$ the value $0$ for even $a$, $1$ for
  $a \equiv \pm 1 \pmod 8$ and $-1$ for $a \equiv \pm 3 \pmod 8$); §6.1, p. 92 (the counts $\mu_{0,2}(N)$ and
  $\mu_{0,3}(N)$ in its formula for $g_0(N)$: products over $p \mid N$ of $1 + \bigl(\tfrac{-4}{p}\bigr)$ and of
  $1 + \bigl(\tfrac{-3}{p}\bigr)$ with these symbols, the first $0$ when $4 \mid N$ and the second $0$ when $2 \mid N$ or
  $9 \mid N$).
