# The three integrals bound the dominating integral of J(U*)

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), let
$Q_d^{\mathrm{réd}}$ be the finite set of [Gauss-reduced](../../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = -d$, let
$h = |Q_d^{\mathrm{réd}}|$ and $a(q) = a$, let $\varphi$ be the series of [the expansion of the dominating series](dominating-series-expansion.md) for
$R = Q_d^{\mathrm{réd}}$ and $U > 0$, let $M > 0$, put $\gamma(s) = M^s \Gamma(s)^2$, and let $\sigma > 1$. Then

$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \varphi(s) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le J_1 + J_2 + J_3,$$

where $J_1$, $J_2$ and $J_3$ are Oesterlé's (3.4.4)–(3.4.6), as in [Oesterlé's (3.4.3)](j-u-star-three-integrals.md):

$$J_1 = h^2 \int d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2 (s - \tfrac12)^{-5} \frac{ds}{2\pi i}, \qquad J_2 = \pi h \int 2^s d^{(s - 1)/2} \gamma(s + \tfrac12) \frac{s}{s - 1} \Bigl(\sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$

$$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} \int 2^{2s} \gamma(s + \tfrac12) \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$

all integrals being on $\operatorname{Re} s = \sigma$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) (p. 314); §3.3, Exemples 1) (p. 316); §3.4, (3.4.3)–(3.4.6) and their argument (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
