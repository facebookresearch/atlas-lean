# Comparing the integrals of J(U*) for comparable measures

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), let $M > 0$, put $\gamma(s) = M^s \Gamma(s)^2$, let $\sigma > 1$, and let $\mu_1, \ldots, \mu_r$ and $\mu'_1, \ldots, \mu'_r$ be
positive measures on $(0, \infty)$ with $\int t^{-\sigma} \, d\mu_j(t) < \infty$ and $\int t^{-\sigma} \, d\mu'_j(t) < \infty$ for each $j$, with transforms $\hat\mu_j(s) = \int_{(0, \infty)} t^{-s} \, d\mu_j(t)$ and $\hat\mu'_j(s) = \int_{(0, \infty)} t^{-s} \, d\mu'_j(t)$ on $\operatorname{Re} s = \sigma$, such that
$\int_0^x \mu_j((0, t]) \, dt \le \int_0^x \mu'_j((0, t]) \, dt$ for every $j$ and every $x \ge 0$. Then, with the kernel $(s - \frac12)^{-3}$ of Oesterlé's (3.4.2),

$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu_1(s) \cdots \hat\mu_r(s) \, (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le
\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu'_1(s) \cdots \hat\mu'_r(s) \, (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i},$$

both sides being real; moreover the integrand on the left is integrable on the line and the left side is nonnegative.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) (p. 314); §3.3, Lemme 3 (p. 316); §3.4, (3.4.1)–(3.4.2) and the comparison step of (3.4.3) (pp. 316–317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
