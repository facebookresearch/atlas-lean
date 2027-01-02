# Oesterlé's effective lower bound for class numbers

Let $D < 0$ be a fundamental discriminant and put $d = |D|$. Let $P(d)$ be the set of primes
dividing $d$ other than the largest one, and let

$$\vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt{p} \rfloor}{p + 1}\right),$$

the empty product being $1$. Then

$$\vartheta(d) \log d \le 7000\, h(D),$$

where $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$, the number of
primitive positive definite reduced binary quadratic forms of discriminant $D$.

For a fundamental discriminant $D$ this $h(D)$ is the class number of the imaginary quadratic field
of discriminant $D$: Oesterlé (§§1.2–1.3) identifies its ideal class group with the proper
equivalence classes of positive definite forms of discriminant $D$, each of which contains exactly
one reduced form, and a form whose discriminant is fundamental is primitive. The correspondence
between form classes and proper ideal classes is
[Form classes and proper ideal classes of an imaginary quadratic order](../form-classes-and-proper-ideal-classes/form-classes-equiv-proper-ideal-classes.md),
for the maximal order.

Oesterlé's Théorème 1 gives an effectively computable constant $C$ with
$\vartheta(d) \log d \le C\, h(D)$ for every such $D$
([the bound up to a constant](oesterle-class-number-bound-effective.md)); his
§5.1 states that $C = 7000$ is admissible for the modular form $f_1$ of his §4.3, referring the
computation to his announced article *Résolution effective du problème du nombre de classes des corps
quadratiques imaginaires*. His later survey (1988, II §9) gives the consequences
$h(-d) = 3 \Rightarrow \log d \le 21000$ and $h(-d) = 5 \Rightarrow \log d \le 35000$.

## Expansion

- The inequality with an unspecified positive constant is stated in [Oesterlé’s class number bound up to a constant](oesterle-class-number-bound-effective.md). Its proof uses [Oesterlé’s form of Goldfeld’s criterion](goldfeld-oesterle-class-number-criterion.md), the [Goldfeld conditions for newforms](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions.md), [Gross and Zagier’s triple zero for the twist of the conductor-37 form](../../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), the [signs of quadratic twists](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/quadratic-twist-sign.md), and the [split-prime bound](../../../algebraic-number-theory/quadratic-fields/class-groups-of-quadratic-fields/split-prime-power-class-number-bound.md).
- For the numerical constant, [Oesterlé’s Petersson norm formula](../oesterle-c1-petersson-norm.md) identifies $c_1$ in the normalization of §4.1. For the finitely many pairs $(M,\Psi)$ of §4.3, make explicit the constants $c_1,c_2,c_3$ of §3.2; $c_4,c_5$ in the Proposition 1 estimates, including the §4.1 formula $c_5=\frac{\pi}{12}N^{3/2}$; and the resulting $c_6$, threshold $\lambda_0$, and function $c_7(\lambda)$ of §3.5. Combine the resulting bounds with $\log d\le h(D)\log 37+\log 4$ when $37$ splits, accounting also for $d=3,4$ outside the analytic hypotheses of §3. Section 5.1 states that $C=7000$ is admissible and refers the numerical calculation to the announced article.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on


- [Oesterlé's class number bound up to a constant](oesterle-class-number-bound-effective.md), whose constants the value $C = 7000$ evaluates
- [Oesterlé’s Petersson norm formula for the leading constant](../oesterle-c1-petersson-norm.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310), §§1.2–1.3 (p. 311–312) and §5.1 (p. 321), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, [proof of Proposition 2.6, p. 615](https://doi.org/10.1017/S0305004125101825), which quotes the bound in this form.
- D. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/).
- B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), 225–320, Chapter I, Proposition (7.4), p. 231 (the elliptic curve whose $L$-function vanishes to order $3$ at $s = 1$) and Theorem (8.1), p. 232 (the resulting class number estimate), [https://doi.org/10.1007/BF01388809](https://doi.org/10.1007/BF01388809).
- J. Oesterlé, *Le problème de Gauss sur le nombre de classes*, Enseign. Math. (2) 34 (1988), 43–67, II §9 (p. 66), [https://doi.org/10.5169/seals-56588](https://doi.org/10.5169/seals-56588).
