# Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three

Let $f_0$ be the unique normalized newform of weight $2$ and level $37$ with
$f_0(-1/(37\tau)) = -37 \tau^2 f_0(\tau)$ (sign $\varepsilon(f_0) = 1$); it is the newform attached to the
elliptic curve $E_0 \colon y^2 + y = x^3 + x^2 - 23x - 50$ of conductor $37$. Let
$\chi_0 = \left(\frac{-139}{\cdot}\right)$ and let $f_1 = f_0 \otimes \chi_0$ be the
[twist](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-characterization.md) of $f_0$ by $\chi_0$, a
normalized newform of weight $2$ and level $37 \cdot 139^2 = 714877$, with sign
$\varepsilon(f_1) = \chi_0(-37) \varepsilon(f_0) = -1$. Then

$$\operatorname{ord}_{s = 1} L(f_1, s) = 3,$$

where $L(f_1, s) = \sum_{n \ge 1} a_n(f_1) n^{-s}$ is continued to $\mathbb{C}$ through
$\Lambda(f_1, s) = 714877^{s/2} (2\pi)^{-s} \Gamma(s) L(f_1, s)$.

Gross and Zagier state it for the elliptic curve $E \colon -139 y^2 = x^3 + 10x^2 - 20x + 8$, of conductor
$714877$: $\operatorname{ord}_{s=1} L(E, s) = \operatorname{rank} E(\mathbb{Q}) = 3$, assuming, as for every curve they consider,
that the series $\sum a_n e^{2\pi i n z}$ of $L(E, s)$ is a newform of weight $2$ and level the conductor
of $E$. Oesterlé's Bourbaki exposé (§4.3, p. 320) states the result for $f_1$, the newform of the twist $E_1$ of $E_0$ by $-139$.

## Expansion

The [weight-two functional equation and Fricke-sign theorem](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md) gives root number $+1$ for $f_0$ from its stated Fricke relation. The [root-number computation for the twist by $-139$](minus-139-twist-negative-root-number.md) gives $-1$ for $f_1$. The remaining steps are:

- State the precise height identity in Gross–Zagier’s Theorem (7.3), p. 231, which combines their Theorem (6.3) with Waldspurger’s theorem. The existing [Gross–Zagier formula page](gross-zagier-formula.md) covers the general relation between the central derivative and the
  [Néron–Tate height](../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
  of a Heegner point.
- Show that the point in Theorem (7.3) for this curve maps to zero in $E(\mathbb Q)\otimes_{\mathbb Z}\mathbb Q$, using the computations cited by Gross and Zagier as references [17] and [39]. The height identity then gives $L'(E,1)=0$; together with root number $-1$, this implies vanishing to order at least three.
- Certify that $L'''(E,1)\ne 0$ by evaluating a rapidly convergent series with rigorous bounds for the truncated tail and for the special functions used in the evaluation. Oesterlé discusses computing higher derivatives on p. 310.
- Establish modularity and identify $L(E,s)$ with $L(f_1,s)$ by exhibiting $E$ as the quadratic twist by $-139$ of a conductor-$37$ curve isogenous over $\mathbb Q$ to $E_0$. Also identify the minimal equation in Oesterlé’s 1988 article with the twist of $E_0$. Give a source or an explicit computation for each identification.

The [Gross–Zagier–Kolyvagin rank-one implication](rank-eq-one-of-simple-zero-l-series.md) is the corresponding result in analytic rank one.

## Depends on

- [Kronecker symbol](../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi_0$
- [Twists of weight-two newforms by quadratic characters](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-characterization.md), for [$f_1$](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-level.md) and [its sign](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-sign.md)

## Proof depends on


- [Gross–Zagier formula for the Heegner point](gross-zagier-formula.md), for the height formula behind Theorem (7.3)
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the sign and the parity of the order of vanishing
- [Hecke eigenvalues and Fricke sign of a weight-two newform](../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign.md)
- [Root number of the −139 twist in the level-37 Fricke −1 case](minus-139-twist-negative-root-number.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §4.3 (p. 320): the curve $E_0$, the newform $f_0$, the twist $E_1$ of conductor $37 \cdot 139^2$ with newform $f_1 = f_0 \otimes \chi_0$, "Gross et Zagier ont prouvé que $L(f_1, s)$ a en $s = 1$ un zéro d'ordre $3$", and $\varepsilon(f_0) = 1$, $\varepsilon(f_1) = \chi_0(-37) = -1$; [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, Proposition (7.4) (p. 231), with the standing modularity assumption and Theorem (7.3) on the same page, and the conductor $714877$ (p. 232), [https://doi.org/10.1007/BF01388809](https://doi.org/10.1007/BF01388809).
- J. Oesterlé, *Le problème de Gauss sur le nombre de classes*, Enseign. Math. (2) 34 (1988), 43–67, II §9 (p. 66), which gives the minimal equation $y^2 + y = x^3 - x^2 - 450823x + 112971139$ for the curve Gross and Zagier verified, [https://doi.org/10.5169/seals-56588](https://doi.org/10.5169/seals-56588).
