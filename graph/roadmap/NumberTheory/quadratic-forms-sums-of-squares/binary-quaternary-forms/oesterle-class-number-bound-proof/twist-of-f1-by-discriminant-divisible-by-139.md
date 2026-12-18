# The twist of $f_1$ by the character of a discriminant divisible by $139$

Let $f_0$, $\chi_0 = \left(\frac{-139}{\cdot}\right)$ and $f_1 = f_0 \otimes \chi_0$, of level $37 \cdot 139^2$, be as in
[Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md),
with signs written as on the page of [twists](../../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md).
Let $D = -d$ be a fundamental discriminant with $139 \mid d$, let $\chi = \left(\frac{D}{\cdot}\right)$, let
$d' = d/139$ and let $\chi' = \left(\frac{d'}{\cdot}\right)$, the primitive character with $\chi'(n) = \chi_0(n) \chi(n)$ for
every $n$ prime to $139$. Then:

1. $f_1 \otimes \chi = f_0 \otimes \chi'$, of level $37 d'^2$ if $37 \nmid d$ and $d'^2$ if $37 \mid d$;
2. $\varepsilon(f_1 \otimes \chi) = -\chi(-37)$ if $37 \nmid d$, and $\varepsilon(f_1 \otimes \chi) = -1$ if $37 \mid d$;
3. $a_{139}(f_0) = -4$, so that the Euler factor of $L(f_1 \otimes \chi, s)$ at $139$ is
    $\bigl(1 + 4\chi'(139)\, 139^{-s} + 139^{1 - 2s}\bigr)^{-1}$.

## Depends on

- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for $f_0$, $\chi_0$ and $f_1$
- [Twists of weight-two newforms by quadratic characters](../../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md), for the twists and their signs
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$, $\chi_0$ and $\chi'$

## Proof depends on

As $-139 \equiv 1 \pmod 4$ is a prime discriminant and $D$ is fundamental, $d' = D/(-139)$ is a positive fundamental
discriminant, prime to $139$; the Kronecker symbol is multiplicative in its upper argument, so
$\chi(n) = \chi_0(n) \chi'(n)$ for every $n$, $\chi'(n) = \chi_0(n)\chi(n)$ for $n$ prime to $139$, and $\chi'(-1) = 1$. Also
$37 \mid d$ exactly when $37 \mid d'$, and $\chi_0(37) = 1$, as $-139 \equiv 9 = 3^2 \pmod{37}$.

- [Twists of weight-two newforms by quadratic characters](../../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md), part 2 for $f_0$ and $\chi_0$ ($\gcd(37, 139^2) = 1$), so $a_n(f_1) = a_n(f_0) \chi_0(n)$; part 1 for $f_1$ and $\chi$: $a_p(f_1 \otimes \chi) = a_p(f_0) \chi_0(p) \chi(p) = a_p(f_0) \chi'(p)$ for all but finitely many $p$; part 2 for $f_0$ and $\chi'$, as $\gcd(37, d'^2) \in \{1, 37\}$ is squarefree: $f_0 \otimes \chi'$ has level $\operatorname{lcm}(37, d'^2)$, coefficients $a_n(f_0) \chi'(n)$, and sign $\chi'(-37)\varepsilon(f_0) = \chi_0(-37)\chi(-37) = -\chi(-37)$ if $37 \nmid d'$, and $\chi'(-1)\bigl(-a_{37}(f_0)\bigr)\varepsilon(f_0) = -a_{37}(f_0)$ if $37 \mid d'$ ($N_1 = 1$, $N_2 = 37$); the uniqueness in part 1 gives $f_1 \otimes \chi = f_0 \otimes \chi'$; $\varepsilon(f_0) = 1$ and $\chi_0(-1) = -1$
- [Euler product, Hecke eigenvalues and Fricke sign of a weight-two newform](../../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md), part 3 for $f_0$ of prime level $37$: in that page's convention $f_0 \mid_2 W_{37} = -f_0$, as $f_0(-1/(37\tau)) = -37\tau^2 f_0(\tau)$, so $-1 = -a_{37}(f_0)$ and $a_{37}(f_0) = 1$, which gives the sign $-1$ when $37 \mid d$; and the Euler product (2.1.1) for $f_0 \otimes \chi'$, of level prime to $139$: its factor at $139$ is $(1 - a_{139}(f_0)\chi'(139)\, 139^{-s} + 139^{1 - 2s})^{-1}$. Oesterlé (§4.3, p. 321) prints this factor $L_{139}(f_0 \otimes \chi_0\chi, s)$ as $(1 \pm 4 \cdot 139^{-s} + 139^{1 - 2s})^{-1}$ when $139 \mid d$ and the character's value at $139$ is $\pm 1$; comparing the two gives $a_{139}(f_0) = -4$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §4.3: the values $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_0 \otimes \chi_0\chi)$ (p. 320) and the factor $L_{139}(f_0 \otimes \chi_0\chi, s)$ and the constants $M = 37^{\alpha}/4\pi^2$ for $139 \mid d$ (p. 321), with the Euler product (2.1.1) of §2.1 (pp. 312–313) and the twists of §2.2 (p. 313), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
