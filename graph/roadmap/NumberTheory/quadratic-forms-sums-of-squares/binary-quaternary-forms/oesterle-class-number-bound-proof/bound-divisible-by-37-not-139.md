# Oesterlé's bound when $37$ divides the discriminant and $139$ does not

There is a real number $c > 0$ such that for every fundamental discriminant $D < 0$ with $d = |D|$ divisible by
$37$ and not by $139$,

$$\vartheta(d) \log d \le c\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

## Depends on

- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3 with his §4.2. Let $\chi = \left(\frac{D}{\cdot}\right)$ and $N = 37 \cdot 139^2$. As $D$ is
fundamental and $37$ is odd, $37 \parallel d$, so $\chi(-37) = 0$, $\gcd(N, d^2) = 37$ is squarefree and $d \ge 37 > 4$.

- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for $f_0$, $\chi_0 = \left(\frac{-139}{\cdot}\right)$, $f_1 = f_0 \otimes \chi_0$ of level $N$, $\operatorname{ord}_{s=1} L(f_1, s) = 3$, $\varepsilon(f_0) = 1$ and $\varepsilon(f_1) = -1$
- [Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md), part 3 for $f_0$ of prime level $37$: in that page's convention $f_0 \mid_2 W_{37} = -f_0$, so $a_{37}(f_0) = 1$
- [Twists of weight-two newforms by quadratic characters](../../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md), part 2: for $f_0$ and $\chi_0$, $a_{37}(f_1) = a_{37}(f_0) \chi_0(37) = 1$, as $-139 \equiv 9 = 3^2 \pmod{37}$, and $a_n(f_1) = a_n(f_0)\chi_0(n)$ is an integer for every $n$, $f_0$ being the newform of the elliptic curve $E_0$ over $\mathbb{Q}$; for $f_1$ and $\chi$, with $N_1 = 139^2$ and $N_2 = 37$, $f_1 \otimes \chi$ has level $N_\chi = 139^2 d^2$ and sign $\chi(-139^2)\bigl(-a_{37}(f_1)\bigr)\varepsilon(f_1) = (-1)(-1)(-1) = -1 = \varepsilon(f_1)$
- [Newforms satisfy Goldfeld's conditions when the level and the squared discriminant have a squarefree gcd](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/newform-goldfeld-oesterle-conditions-squarefree-gcd.md), applied to $f = f_1$: (C1)–(C4) hold for $M = \sqrt{N N_\chi}/(4\pi^2 d) = 37^{1/2} \cdot 139^2/4\pi^2$, the same for every such $d$, and $\Psi(s) = L(f_1, s) L(f_1 \otimes \lambda, s)$; and, as the $a_p(f_1)$ are integers, $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for every $p \in P(d)$, $p = 37$ included
- [Oesterlé's form of Goldfeld's class number criterion](../goldfeld-oesterle-class-number-criterion.md), for $c\, h(D) \ge \min\bigl(1, \prod_{p \in P(d)} |G_p(1)|/(1 + p^{-1})\bigr) \log d \ge \vartheta(d) \log d$ with $c$ the constant of the datum $(M, \Psi)$, the last inequality because each factor of $\vartheta(d)$ lies in $(0, 1]$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310), §4.2 (p. 320) and §4.3 (pp. 320–321), with §§2.1–2.2 (pp. 312–313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
