# Oesterlé's bound when $37$ divides the discriminant and $139$ does not

There is a real number $c > 0$ such that for every fundamental discriminant $D < 0$ with $d = |D|$ divisible by
$37$ and not by $139$,

$$\vartheta(d) \log d \le c\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

## Expansion

This node is still to be broken down. Oesterlé's §4.3 treats these discriminants with the newform $f_1$ of level
$N = 37 \cdot 139^2$ and the common-prime construction of his §4.2. A good expansion states and links:

- a page beside [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md)
  stating Oesterlé's §4.2 when $\gcd(N, d^2)$ is squarefree: for a normalized newform $f$ of weight $2$ and level $N$
  whose $L$-function vanishes to order at least $3$ at $s = 1$, and an imaginary quadratic field of discriminant $-d$,
  $d > 4$, whose character $\chi$ satisfies $\varepsilon(f \otimes \chi) = \varepsilon(f)$, the data
  $M = \sqrt{N N_\chi}/(4\pi^2 d)$, $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$ and $G(s) = L(f, s) L(f \otimes \chi, s) \Psi(s)^{-1}$,
  $N_\chi$ the level of $f \otimes \chi$, satisfy the conditions (C1)–(C4) of
  [Oesterlé's form of Goldfeld's criterion](../goldfeld-oesterle-class-number-criterion.md);
- for $f = f_1$ and $37 \mid d$, $139 \nmid d$: Oesterlé's value $M = 37^{1/2} \cdot 139^2 / 4\pi^2$ and his
  $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_0 \otimes \chi_0 \chi) = -1 = \varepsilon(f_1)$ when $\chi(-37) = 0$, each with a
  source or a recorded computation;
- the bound $|G_{37}(1)|/(1 + 37^{-1}) \ge 1 - \lfloor 2\sqrt{37} \rfloor/38$ when $37 \in P(d)$, with a source or a recorded
  computation.

## Depends on

- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for $f_1 = f_0 \otimes \chi_0$, $\operatorname{ord}_{s=1} L(f_1, s) = 3$ and $\varepsilon(f_1) = -1$
- [Exact level of a quadratic twist](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-level.md), for $N_\chi$
- [Root number of a quadratic twist](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-sign.md), for $\varepsilon(f_1 \otimes \chi)$ when $\gcd(N, d^2) = 37$ is squarefree
- [Oesterlé's form of Goldfeld's class number criterion](../goldfeld-oesterle-class-number-criterion.md), applied to the datum $(M, \Psi)$ above

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310), §4.2 (p. 320) and §4.3 (pp. 320–321), with §§2.1–2.2 (p. 313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
