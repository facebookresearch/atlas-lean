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

This node is still to be broken down. A good expansion states and links:

- the reduction to [Oesterlé's form of Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md) through
  [the conditions satisfied by newforms vanishing to order at least three](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md), Oesterlé's §4,
  for the case of a weight-two newform;
- the relation between $L(1, \chi)$ and $h(-d)$ (Dirichlet's class number formula).

## Depends on

- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md), as its effective form

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/): « Let $E$ be an elliptic curve over $\mathbb{Q}$ with conductor $N$. If $E$ has complex multiplication and the $L$-function associated to $E$ has a zero of order $g$ at $s = 1$, then for any real primitive Dirichlet character $\chi \pmod d$ with $(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$, we have $L(1, \chi) > \frac{c_2}{g^{4g} N^{13}} \cdot \frac{(\log d)^{g - \mu - 1} \exp\bigl(-21 g^{1/2} (\log \log d)^{1/2}\bigr)}{\sqrt d}$, where $\mu = 1$ or $2$ is suitably chosen so that $\chi(-N) = (-1)^{g - \mu}$, and the constants $c_1, c_2 > 0$ can be effectively computed and are independent of $g$, $N$ and $d$ », and « Theorem 1 is also true for elliptic curves $E$ without complex multiplication provided $L_E(s)$ comes from a cusp form of $\Gamma_0(N)$ as conjectured by Weil ».
- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2 and Théorème 2 (pp. 312–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/), for the simplified form.
