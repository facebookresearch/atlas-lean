# Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), let $K = \mathbb{Q}(\sqrt{-d})$,
let $Q_d^{\mathrm{réd}}$ be the finite set of [Gauss-reduced](../../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = -d$,
let $h = |Q_d^{\mathrm{réd}}|$ and $a(q) = a$. Let $b_n$ and $b^0_n$ be the coefficients of

$$B(s) = \sum_{q \in Q_d^{\mathrm{réd}}} \Bigl(a(q)^{-s} + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, n) = 1} q(m, n)^{-s}\Bigr) \quad\text{and}\quad \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s},$$

and $z_n$ those of $\zeta(2s)^2$. Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$, and let $\Psi(s) = \sum \psi_n n^{-s}$ and $G(s) = \sum g_n n^{-s}$ satisfy Oesterlé's
condition (C1) in the form $|\psi_n n^{-1/2}| \le z_n$ and $|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$ for $n \ge 1$. For $U \ge 1$ let
$G(U^*, s) = \sum g_n n^{-s}$ over the $n$ that have a prime factor $\ge U$, and let $J(U^*)$ be the integral, on $\operatorname{Re} s = \sigma + \frac12$, of
[Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md). For $\sigma > 1$ put (Oesterlé's (3.4.4)–(3.4.6))

$$J_1 = h^2 \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2 (s - \tfrac12)^{-5} \, \frac{ds}{2\pi i},$$

$$J_2 = \pi h \int_{\sigma - i\infty}^{\sigma + i\infty} 2^s d^{(s - 1)/2} \gamma(s + \tfrac12) \frac{s}{s - 1} \Bigl(\sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i},$$

$$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} \int_{\sigma - i\infty}^{\sigma + i\infty} 2^{2s} \gamma(s + \tfrac12) \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i}.$$

Then for every $U \ge 1$ and $\sigma > 1$, $|J(U^*)| \le J_1 + J_2 + J_3$ (Oesterlé's (3.4.3)).

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) (p. 314); §3.4, (3.4.3)–(3.4.6) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
