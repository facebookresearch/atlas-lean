# Herbrand's function and the upper numbering

Herbrand's functions, the ramification groups in the upper numbering of a finite Galois extension of local fields,
Herbrand's theorem, and the upper-numbering filtration of the Galois group of an infinite Galois extension, in
particular of the absolute Galois group of a $p$-adic field.

Here a local field is a field complete for a discrete valuation, with perfect residue field of characteristic
$p > 0$. Let $L/K$ be a finite Galois extension of local fields, $G = \operatorname{Gal}(L/K)$, and $G_i$
($i \ge -1$ an integer) its ramification groups in the lower numbering, as in
[Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md). For a real number $u \ge -1$ put
$G_u = G_i$, where $i$ is the smallest integer $\ge u$, and

$$\varphi_{L/K}(u) = \int_0^u \frac{dt}{(G_0 : G_t)},$$

where $(G_0 : G_t)$ is read as $(G_{-1} : G_0)^{-1}$ for $t = -1$ and as $1$ for $-1 < t \le 0$, so that
$\varphi_{L/K}(u) = u$ for $-1 \le u \le 0$. The function $\varphi_{L/K}$ is a continuous, piecewise linear,
strictly increasing and concave homeomorphism of $[-1, \infty)$ onto itself; write $\psi_{L/K}$ for its inverse. The
**ramification groups in the upper numbering** are

$$G^v = G_{\psi_{L/K}(v)} \qquad (v \ge -1),$$

so that $G^{-1} = G$, $G^0 = G_0$ and $G^v = 1$ for all large $v$. **Herbrand's theorem** says that for a
Galois subextension $K'/K$ with $H = \operatorname{Gal}(L/K')$ one has $G_u H / H = (G/H)_{\varphi_{L/K'}(u)}$,
and hence, with the transitivity $\psi_{L/K} = \psi_{L/K'} \circ \psi_{K'/K}$, $G^v H / H = (G/H)^v$ for
every $v \ge -1$.

For an infinite algebraic Galois extension $L$ of a local field $K$, with group $G$ ($L$ itself need not be
complete or discretely valued), the
**ramification groups in the upper numbering** are

$$G^v = \varprojlim_{L'} \operatorname{Gal}(L'/K)^v \qquad (v \ge -1),$$

the limit over the finite Galois extensions $L'/K$ inside $L$, along the maps that Herbrand's theorem makes
surjective. They form a decreasing filtration of $G$ by closed normal subgroups that is left continuous,
$G^v = \bigcap_{w < v} G^w$, with $\bigcap_{v} G^v = 1$, since each $\operatorname{Gal}(L'/K)^v$ is trivial for
large $v$, and $(G/H)^v = G^v H/H$ for every closed normal subgroup $H$. For a finite extension $K$ of
$\mathbb{Q}_p$ and $L = \overline{K}$ this gives the filtration $(G_K^v)_{v \ge -1}$ of the absolute Galois group
$G_K$, with $G_K^v$ equal to the inertia group $I_K$ for $-1 < v \le 0$ and contained in the wild inertia group
$P_K$ for $v > 0$: at each finite level $\operatorname{Gal}(L'/K)^v$ lies in $G_1$, the image of $P_K$, for
$v > 0$.

Sources: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
archived at [Theory of p-adic Galois Representations](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf), §1.3.3,
pp. 25–28, and §1.3.4, pp. 28–29; H. Darmon, F. Diamond and R. Taylor, "Fermat's Last Theorem", in *Current
Developments in Mathematics, 1995*, International Press, 1995, §2.1, pp. 50–51 of the authors' text at
[Fermat's Last Theorem](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf).

**Properties of the Herbrand function.** For the finite extension $L/K$ above, write $\varphi=\varphi_{L/K}$.
It fixes $-1$ and $0$. The formula (1.40) in
[The Herbrand function of a finite Galois extension of local fields](the-herbrand-function.md)
describes its affine pieces on $[m,m+1]$ for integers $m\ge 0$. For the inclusions $G_{i+1}\subseteq G_i$
and the eventual triviality of $G_i$, see
[Ramification groups form a decreasing filtration by normal subgroups](../ramification-groups-in-the-lower-numbering/ramification-groups-form-a-decreasing-filtration.md).

The one-sided derivatives on $[-1,+\infty)$ are:

- [The left derivative of `φ`](has-deriv-within-at-herbrand-function-ii.md) at $u>-1$ is $1/(G_0:G_u)$.
- [The right derivative of `φ`](has-deriv-within-at-herbrand-function-ic.md) at $u\ge -1$ is $1/(G_0:G_u)$
  off the integers and $1/(G_0:G_{u+1})$ at integers, including $u=-1$.

For uniqueness, see [`φ` is characterized by its right derivative](eq-on-herbrand-function-of-has-deriv-wit.md):
among continuous piecewise linear functions on $[-1,+\infty)$, only $\varphi$ fixes $-1$ and $0$ and has
these one-sided derivatives. The inverse on this closed ray is the restriction of $\psi_{L/K}$; see
[Symm herbrand Homeomorph apply](symm-herbrand-homeomorph-apply.md).

Source: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
§1.3.3, pp. 26–27, Proposition 1.69; p. 27, after Theorem 1.71.

- [The Herbrand function of a finite Galois extension of local fields](the-herbrand-function.md)
- [The Herbrand function through i_G](the-herbrand-function-through-i-g.md)
- [Herbrand's theorem](herbrand-s-theorem.md)
- [Transitivity of the Herbrand functions](transitivity-of-the-herbrand-functions.md)
- [Upper numbering of the ramification groups of a finite Galois extension](upper-numbering-of-a-finite-galois-extension.md)
- [The upper numbering is compatible with quotients](upper-numbering-and-quotients.md)
- [Upper numbering of an infinite Galois extension of a local field](upper-numbering-of-an-infinite-galois-extension.md)
- [Upper numbering of an infinite Galois extension under subgroups and quotients](upper-numbering-of-infinite-extensions-under-subgroups-and-quotients.md)
- [Upper ramification filtration of the absolute Galois group of a p-adic field](upper-ramification-filtration-of-an-absolute-galois-group.md)

- [A primitive of an antitone function is concave](concave-on-interval-integral.md)

- [Coe herbrand Order Iso](coe-herbrand-order-iso.md)

- [Concave On herbrand Function](concave-on-herbrand-function.md)

- [Continuous herbrand Function](continuous-herbrand-function.md)

- [`ψ` is continuous](continuous-herbrand-psi.md)

- [`φ` is characterized by its right derivative](eq-on-herbrand-function-of-has-deriv-wit.md)

- [`G^v = 1` for large `v`](exists-upper-ramification-group-eq-bot.md)

- [The derivative of `φ` off the integers](has-deriv-at-herbrand-function.md)

- [The right derivative of `φ`](has-deriv-within-at-herbrand-function-ic.md)

- [The right derivative of `φ` at an integer](has-deriv-within-at-herbrand-function-ic-2.md)

- [The left derivative of `φ`](has-deriv-within-at-herbrand-function-ii.md)

- [The integrand `1 / (G_0 : G_t)`](herbrand-density.md)

- [Herbrand Density antitone](herbrand-density-antitone.md)

- [Herbrand Density eq card div](herbrand-density-eq-card-div.md)

- [The integrand `1 / (G_0 : G_t)` along a homomorphism](herbrand-density-eq-of-ramification-grou.md)

- [Herbrand Density of le zero](herbrand-density-of-le-zero.md)

- [Herbrand Density pos](herbrand-density-pos.md)

- [The Herbrand function on `(m - 1, m)`](herbrand-function-add-one-eq.md)

- [The Herbrand function on `(m, m + 1)`](herbrand-function-eq.md)

- [The Herbrand function along a homomorphism](herbrand-function-eq-of-ramification-gro.md)

- [Herbrand Function herbrand Psi](herbrand-function-herbrand-psi.md)

- [The Herbrand function at integers](herbrand-function-nat-cast-add-one.md)

- [Herbrand Function neg one](herbrand-function-neg-one.md)

- [Herbrand Function of le zero](herbrand-function-of-le-zero.md)

- [Herbrand Function zero](herbrand-function-zero.md)

- [`φ` is a homeomorphism of `(-1, +∞)` onto itself](herbrand-homeomorph.md)

- [Herbrand Homeomorph apply](herbrand-homeomorph-apply.md)

- [`φ` as an order isomorphism](herbrand-order-iso.md)

- [The inverse Herbrand function `ψ`](herbrand-psi.md)

- [`ψ` as an integral](herbrand-psi-eq-integral.md)

- [The inverse Herbrand function along a homomorphism](herbrand-psi-eq-of-ramification-group-eq.md)

- [Herbrand Psi herbrand Function](herbrand-psi-herbrand-function.md)

- [Herbrand Psi of le zero](herbrand-psi-of-le-zero.md)

- [Image herbrand Function Ici](image-herbrand-function-ici.md)

- [Interval Integrable herbrand Density](interval-integrable-herbrand-density.md)

- [Monotone rel Index upper Ramification Group](monotone-rel-index-upper-ramification-gr.md)

- [Strict Mono herbrand Function](strict-mono-herbrand-function.md)

- [Strict Mono herbrand Psi](strict-mono-herbrand-psi.md)

- [Surjective herbrand Function](surjective-herbrand-function.md)

- [Symm herbrand Homeomorph apply](symm-herbrand-homeomorph-apply.md)

- [Ramification groups in the upper numbering](upper-ramification-group.md)

- [Upper Ramification Group antitone](upper-ramification-group-antitone.md)

- [Upper ramification groups along a homomorphism](upper-ramification-group-eq-comap-of-ram.md)

- [`G^{φ(u)} = G_u`](upper-ramification-group-herbrand-functi.md)

- [`G^{-1} = G`](upper-ramification-group-neg-one.md)

- [Upper Ramification Group of le zero](upper-ramification-group-of-le-zero.md)

- [`G^0 = G_0`](upper-ramification-group-zero.md)

- [Transitivity of the Herbrand functions](herbrand-function-eq-comp.md)

- [Transitivity of `ψ`](herbrand-psi-eq-comp.md)

- [Herbrand's formula (1.42)](i-g-map-sub-one-eq-herbrand-function.md)

- [`i_G` along a coset](i-g-mul-eq-min.md)

- [`G_u` through `i_G`](mem-ramification-group-ceil-iff.md)

- [Upper ramification groups through a common generator](upper-ramification-group-properties-of-a.md)
