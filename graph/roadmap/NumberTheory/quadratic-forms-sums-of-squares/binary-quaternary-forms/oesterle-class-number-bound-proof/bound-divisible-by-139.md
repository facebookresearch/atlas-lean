# Oesterlé's bound when $139$ divides the discriminant

There is a real number $c > 0$ such that for every fundamental discriminant $D < 0$ with $d = |D|$ divisible by
$139$,

$$\vartheta(d) \log d \le c\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

## Expansion

This node is still to be broken down. Let $\chi = \left(\frac{D}{\cdot}\right)$. What is missing is a sourced datum for
the discriminants with $\chi(-37) \ne -1$: a constant $M$ and a Dirichlet series $\Psi$ that, with
$G = L(f_1, s) L(f_1 \otimes \chi, s) \Psi(s)^{-1}$, satisfy the conditions (C1)–(C4) of
[Oesterlé's form of Goldfeld's criterion](../goldfeld-oesterle-class-number-criterion.md), with the bound
$|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for $p \in P(d)$ dividing $37 \cdot 139$. Oesterlé's §4.3
takes $\Psi(s) = L(f_1, s) L(f_1 \otimes \lambda, s) L_{139}(f_0 \otimes \chi_0\chi, s)$, following his §4.2 at $p = 139$, whose
square divides $\gcd(37 \cdot 139^2, d^2)$. As $139^2$ divides the level of $f_1$, $L(f_1, s)$ and $L(f_1 \otimes \lambda, s)$ have
Euler factor $1$ at $139$, so the coefficient of this $\Psi$ at $n = 139$ is that of $L_{139}(f_0 \otimes \chi_0\chi, s)$, which is
$\mp 4$ by [the twist of $f_1$ by the character of a discriminant divisible by $139$](twist-of-f1-by-discriminant-divisible-by-139.md);
the coefficients of $\zeta(2s - 1)^2$ vanish at every $n$ that is not a square, so this $\Psi$ does not satisfy
$\Psi \ll \zeta(2s - 1)^2$, the first half of (C1), for instance for $d = 695$.

## Depends on

- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3, by cases on $\chi(-37)$. Let $\chi'$, $d' = d/139$, $f_0$ and $f_1$ be as on the twist page
below, and write $X = 139^{-s}$.

- [A split prime to the power of the class number is at least $|D|/4$](../../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md), with $p = 37$, when $\chi(37) = 1$, that is $\chi(-37) = -1$: $\vartheta(d) \log d \le \log d \le (\log 37 + \log 4)\, h(D)$, as for the discriminants prime to $37 \cdot 139$
- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for $f_0$, $f_1 = f_0 \otimes \chi_0$, $\operatorname{ord}_{s=1} L(f_1, s) = 3$ and $\varepsilon(f_1) = -1$
- [The twist of $f_1$ by the character of a discriminant divisible by $139$](twist-of-f1-by-discriminant-divisible-by-139.md), for $f_1 \otimes \chi = f_0 \otimes \chi'$, its level $37^{e} d'^2$ ($e = 1$ if $37 \nmid d$, $e = 0$ if $37 \mid d$), its sign, which is $\varepsilon(f_1) = -1$ whenever $\chi(-37) \ne -1$, and its Euler factor $(1 + 4\chi'(139) X + 139 X^2)^{-1}$ at $139$; with $N = 37 \cdot 139^2$, $\sqrt{N \cdot 37^{e} d'^2}/(4\pi^2 d)$ is Oesterlé's $M = 37^{\alpha}/4\pi^2$, $\alpha = 1$ or $\tfrac12$
- When $\chi(-37) \ne -1$, a datum that satisfies (C1), recomputed here and not stated by the source: replace Oesterlé's factor at $139$ by $\Psi_{139} = \bigl((1 + 4\chi'(139) X + 139 X^2)(1 - 4\chi'(139) X + 139 X^2)\bigr)^{-1}$, the factor at $139$ of $L(g, s) L(g \otimes \lambda, s)$ for $g = f_0 \otimes \chi'$, keeping $M$. Then $G_{139} = 1 - 4\chi'(139) X + 139 X^2$; $\Psi G = L(f_1, s) L(f_1 \otimes \chi, s)$ is unchanged, so (C3) is as in Oesterlé's construction; $\Psi$ differs from $L(f_1, s) L(f_1 \otimes \lambda, s)$ by a finite Euler factor that is holomorphic and nonzero on $\operatorname{Re} s > \tfrac12$, so (C4) follows from [Goldfeld's condition (C4) for $L(f, s) L(f \otimes \lambda, s)$](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/condition-c4-for-newform.md) for $f_1$; $\Psi_{139}$ has only even powers of $X$, and its roots pair as for a [Satake pair of local exponent $0$](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/psi-coefficient-bound.md), which bounds it by the factor $(1 - 139 X^2)^{-2}$ of $\zeta(2s - 1)^2$; $G_{139}$ has the shape of (C2), with roots of absolute value $\sqrt{139}$, and is bounded by the factor $(1 + 139^{1/2} X)^2$ of $\bigl(\zeta_K(s - \tfrac12)/\zeta(2s - 1)\bigr)^2$ at the ramified prime $139$, as $4 \le 2\sqrt{139}$; and [the bound for the Euler factor `G_p(1)`](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-euler-factor-norm-div-ge.md), with $a = -4\chi'(139)$, gives $|G_{139}(1)|/(1 + 139^{-1}) \ge 1 - 23/140$. The other Euler factors are those of Oesterlé's construction, as in [Euler factors of $L(f \otimes \chi, s)/L(f \otimes \lambda, s)$](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/g-euler-factors.md) and [the case of a squarefree $\gcd$](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/newform-goldfeld-oesterle-conditions-squarefree-gcd.md) at $37$. Whether this is the minor modification Oesterlé intended cannot be read from the exposé
- [Oesterlé's form of Goldfeld's class number criterion](../goldfeld-oesterle-class-number-criterion.md), for the finitely many data, $\alpha \in \{1, \tfrac12\}$ and $\chi'(139) = \pm 1$, and $c$ the largest of their constants and $\log 37 + \log 4$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310), §4.2 (p. 320) and §4.3 (pp. 320–321), with §1.4 a) (p. 312) and §§2.1–2.2 (p. 313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
