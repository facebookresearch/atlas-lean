# Oesterlé's bound when the discriminant is prime to $37 \cdot 139$

There is a real number $c > 0$ such that for every fundamental discriminant $D < 0$ with $d = |D|$ prime to
$37 \cdot 139$,

$$\vartheta(d) \log d \le c\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

## Depends on

- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3. Let $\chi = \left(\frac{D}{\cdot}\right)$, so $\chi(-1) = -1$; as $37 \nmid d$, $\chi(37) = \pm 1$.

- [A split prime to the power of the class number is at least $|D|/4$](../../../../algebraic-number-theory/quadratic-fields/class-groups-of-quadratic-fields/split-prime-power-class-number-bound.md), with $p = 37$: if $\chi(37) = 1$, that is $\chi(-37) = -1$, then $37^{h(D)} \ge d/4$, that is $h(D) \log 37 \ge \log(d/4)$, so $\vartheta(d) \log d \le \log d \le h(D) \log 37 + \log 4 \le (\log 37 + \log 4)\, h(D)$; for $d \in \{3, 4\}$, $\vartheta(d) = 1$, $h(D) = 1$ and $\log d \le \log 4$
- [Class numbers of the discriminants $-3$, $-4$ and $-12$](../kronecker-s-class-number-sums/gauss-class-number-small.md), for $h(-3) = h(-4) = 1$
- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for the newform $f_1 = f_0 \otimes \chi_0$ of level $37 \cdot 139^2$ with $\operatorname{ord}_{s=1} L(f_1, s) = 3$, $\varepsilon(f_0) = 1$ and $\varepsilon(f_1) = -1$
- [Uniqueness of the twisted newform](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-characterization.md), for the iterated twist
- [Root number of a quadratic twist](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-sign.md), for $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_0 \otimes \chi_0\chi) = \chi_0\chi(-37) = -\chi(-37)$, so that $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_1)$ when $\chi(-37) = 1$, that is $\chi(37) = -1$
- [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md), applied to $f = f_1$ when $\chi(37) = -1$ and $d > 4$: (C1)–(C4) hold for the single datum $M = 37 \cdot 139^2 / 4\pi^2$, $\Psi(s) = L(f_1, s) L(f_1 \otimes \lambda, s)$, and, as $f_1$ is the newform of an elliptic curve over $\mathbb{Q}$ and so has integer coefficients, $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for every $p \in P(d)$
- [Oesterlé's form of Goldfeld's class number criterion](../goldfeld-oesterle-class-number-criterion.md), for $c_6\, h(D) \ge \min\bigl(1, \prod_{p \in P(d)} |G_p(1)|/(1 + p^{-1})\bigr) \log d \ge \vartheta(d) \log d$ with $c_6$ the constant of the datum $(M, \Psi)$, the last inequality because each factor of $\vartheta(d)$ lies in $(0, 1]$; then $c = \max(c_6, \log 37 + \log 4)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and its proof in §4.3 (pp. 320–321), with §1.4 a) (p. 312), §§2.1–2.2 (p. 313), §4.1 and Proposition 2 (p. 319) and Théorème 2 (p. 318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
