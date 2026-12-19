# Small coefficients of the reduced-forms series and the class number

Let $D < 0$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md) with $D \ne -4$, let $Q$ be the set of
[Gauss-reduced](../../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = D$, $a(q) = a$, and let $b_n$ be the coefficients of

$$B(s) = \sum_{q \in Q} \Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, k) = 1} q(m, k)^{-s}\Bigr).$$

Then for every natural number $N \le \sqrt{|D|}/2$,

$$\sum_{n \le N} b_n \le h(D),$$

$h(D)$ being the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md).

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), the elementary properties of reduced forms ($q(m, k) \ge c > \sqrt d/2$ for $k \ge 1$ when $d \ne 4$, and the $h$ reduced forms), and §1.4 b) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
