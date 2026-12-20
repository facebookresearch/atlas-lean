# Oesterlé's bound when $139$ divides the discriminant

There is a real number $c > 0$ such that for every fundamental discriminant $D < 0$ with $d = |D|$ divisible by
$139$,

$$\vartheta(d) \log d \le c\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

## Expansion

This node is still to be broken down. Let $\chi = \left(\frac{D}{\cdot}\right)$. When $\chi(-37) = -1$ the
[split-prime bound](../../../../algebraic-number-theory/quadratic-fields/class-groups-of-quadratic-fields/split-prime-power-class-number-bound.md) with
$p = 37$ gives the inequality, as for the discriminants prime to $37 \cdot 139$. When $\chi(-37) \ne -1$, Oesterlé's
§4.3 applies the common-prime construction of his §4.2 with $M = 37^{\alpha}/4\pi^2$ ($\alpha = 1$ or $\tfrac12$ as
$37 \nmid d$ or $37 \mid d$), and with $\Psi$ taking at $139$ the Euler factor of the newform $f_0 \otimes \chi'$, where
$\chi'$ is the primitive character inducing $\chi_0 \chi$ (the product of the two characters extended by zero vanishes at
$139$). As printed that $\Psi$ does not satisfy (C1) at $139$. A good expansion states a sourced treatment of these
discriminants, with the Euler factors $G_{37}$ and $G_{139}$ and the bound
$|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for $p \in P(d)$ dividing $37 \cdot 139$, each with a source
or a recorded computation.

## Depends on

- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

- [A split prime to the power of the class number is at least $|D|/4$](../../../../algebraic-number-theory/quadratic-fields/class-groups-of-quadratic-fields/split-prime-power-class-number-bound.md), with $p = 37$, when $\chi(37) = 1$
- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for $f_0$, $f_1 = f_0 \otimes \chi_0$ and $\operatorname{ord}_{s=1} L(f_1, s) = 3$
- [Uniqueness of the twisted newform](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-characterization.md), for $f_1 \otimes \chi = f_0 \otimes \chi_0\chi$
- [Root number of a quadratic twist](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-sign.md), for its sign
- [Oesterlé's form of Goldfeld's class number criterion](../goldfeld-oesterle-class-number-criterion.md), for the datum $(M, \Psi)$ once (C1)–(C4) hold

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310), §4.2 (p. 320) and §4.3 (pp. 320–321), with §1.4 a) (p. 312) and §§2.1–2.2 (p. 313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
