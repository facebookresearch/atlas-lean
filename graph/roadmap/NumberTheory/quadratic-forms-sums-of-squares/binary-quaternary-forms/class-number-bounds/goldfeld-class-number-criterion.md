# Goldfeld's class number criterion

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$ that has complex multiplication, or whose $L$-function $L_E(s)$
comes from a cusp form for $\Gamma_0(N)$, and suppose that $L_E(s)$ has a zero of order $g$ at $s = 1$. Then there are constants
$c_1, c_2 > 0$, effectively computable and independent of $g$, $N$ and $d$, such that for every real primitive Dirichlet character
$\chi \pmod d$ with $\gcd(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$,

$$L(1, \chi) > \frac{c_2}{g^{4g} N^{13}} \cdot \frac{(\log d)^{g - \mu - 1} \exp\bigl(-21 g^{1/2} (\log \log d)^{1/2}\bigr)}{\sqrt d},$$

where $\mu \in \{1, 2\}$ is chosen so that $\chi(-N) = (-1)^{g - \mu}$. When $\chi$ is the character of an imaginary quadratic
field of discriminant $-d$, $d > 4$, the class number formula $h(-d) = \sqrt d\, L(1, \chi)/\pi$ turns this into an effective lower
bound for $h(-d)$, which tends to infinity with $d$ when $g - \mu - 1 \ge 1$, for instance when $g \ge 3$ and $\mu = 1$.

This is Goldfeld's Theorem 1 (1976). [Oesterlé's form of Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md) is the simplified, effective form of
the method used for the effective class number bounds.

## Expansion

- Prove that there is an effectively computable constant $c_1 > 0$, independent of $g$, $N$ and $d$, such that for every elliptic curve $E$ over $\mathbb{Q}$ of conductor $N$ that has complex multiplication or whose $L$-function $L_E(s)$ comes from a [cusp form](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) for $\Gamma_0(N)$, with $L_E(s)$ vanishing to order $g$ at $s = 1$, every real primitive Dirichlet character $\chi \pmod d$ with $\gcd(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$, and $\mu \in \{1, 2\}$ with $\chi(-N) = (-1)^{g - \mu}$, $L(1, \chi) \gg \dfrac{g^{-4g} N^{-13} (\log d)^{g - \mu - 1}}{\sqrt d\, (\log \log d)^{g - \mu + 6}} \prod_{p < (\log d)^{8g},\ \chi(p) \neq -1} \bigl(1 + p^{-1/2}\bigr)^{-4}$, with an effectively computable implied constant independent of $g$, $N$ and $d$ (Goldfeld, 1976, Section 4, Theorem 5, p. 643).
- Prove that for $g \ge 1$ the bound of Theorem 5 together with [Goldfeld's dichotomy for $L(1, \chi)$ when few small primes have $\chi(p) \ne -1$](../../../zeta-l-functions/dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/goldfeld-lemma-9-alternative.md) gives the lower bound for $L(1, \chi)$ in the statement whenever that set of primes is small enough for the dichotomy to apply (stated without proof in Goldfeld, 1976, Section 4, p. 643).
- Find a source for the case in which $L(1, \chi) < (\log d)^{g - \mu - 1} d^{-1/2}$ and the set $\mathcal P$ of primes $p < (\log d)^{8g}$ with $\chi(p) \ne -1$ has $|\mathcal P| \ge \log(\tfrac14 \sqrt d)/(8 g \log \log d)$.
- Find a source for the case $g = 0$ of the statement.
- Prove that $L(1, \chi) = 2\pi h/(w\sqrt d)$ when $\chi(-1) = -1$, where $h$ is the class number and $w$ the number of roots of unity of the quadratic field $\mathbb Q(\sqrt{\chi(-1) d})$ (stated without proof in Goldfeld, 1976, Section 1, (1), p. 623).
- Find a source for $w = 2$ when $\chi$ is the character of an imaginary quadratic field of discriminant $-d$ with $d > 4$, which turns that formula into $h(-d) = \sqrt d\, L(1, \chi)/\pi$.
- Prove the reduction to [Oesterlé's form of Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md) through [the conditions satisfied by newforms vanishing to order at least three](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md) for the case of a weight-two newform: if $f$ is a [normalized newform](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $N$ whose $L$-function has a zero of order at least $3$ at $s = 1$, then the conditions (C1)–(C4) of Oesterlé's form hold for every imaginary quadratic field whose discriminant $-d$ (with $d > 4$, as Oesterlé's §3 assumes) is prime to $N$ and whose character $\chi$ satisfies $\chi(-N) = 1$ (stated without proof in Oesterlé, 1985, §4.1, Proposition 2, p. 319).

## Depends on

- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md), as its effective form
- [Cusp form](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)

## Proof depends on

- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md)
- [Goldfeld's dichotomy for L(1, χ) when few small primes have χ(p) ≠ −1](../../../zeta-l-functions/dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/goldfeld-lemma-9-alternative.md)
- [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md)
- [Is Gamma0 Newform](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/is-gamma0-newform.md)

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/): « Let $E$ be an elliptic curve over $\mathbb{Q}$ with conductor $N$. If $E$ has complex multiplication and the $L$-function associated to $E$ has a zero of order $g$ at $s = 1$, then for any real primitive Dirichlet character $\chi \pmod d$ with $(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$, we have $L(1, \chi) > \frac{c_2}{g^{4g} N^{13}} \cdot \frac{(\log d)^{g - \mu - 1} \exp\bigl(-21 g^{1/2} (\log \log d)^{1/2}\bigr)}{\sqrt d}$, where $\mu = 1$ or $2$ is suitably chosen so that $\chi(-N) = (-1)^{g - \mu}$, and the constants $c_1, c_2 > 0$ can be effectively computed and are independent of $g$, $N$ and $d$ », and « Theorem 1 is also true for elliptic curves $E$ without complex multiplication provided $L_E(s)$ comes from a cusp form of $\Gamma_0(N)$ as conjectured by Weil ».
- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2 and Théorème 2 (pp. 312–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/), for the simplified form.
