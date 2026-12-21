# The local Euler factors at inert and ramified primes

Let $-d$ be a fundamental discriminant, $K = \mathbb{Q}(\sqrt{-d})$, $\chi = \left(\frac{-d}{\cdot}\right)$, and $\nu(n) = \sum_{e \mid n} |\mu(e)| \chi(n/e)$ the coefficients of $\zeta_K(s)/\zeta(2s)$. Let $G(s) = \sum_{n \ge 1} g_n n^{-s}$ converge absolutely for $\operatorname{Re} s > 3/2$ and equal there $\prod_p G_p(s)$, with $G_p(s) = (1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})/\bigl((1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})\bigr)$ and $|\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p$ (Oesterlé's condition (C2), as in [Oesterlé's fundamental identity](../../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md)). Let $(c_n)_{n \ge 1}$ be real numbers with $|g_n n^{-1/2}| \le \sum_{kl = n} c_k c_l$ for every $n \ge 1$ (the form that condition (C1) takes in [the bound for $J(U^*)$](../bound-for-j-u-star.md), with $c_n$ in place of its $b_n$), and let $p$ be a prime at whose powers $c$ is proportional to $\nu$: $c_{p^i} = c_1 \nu(p^i)$ for every $i \ge 0$.

**Lemma.** On the half-plane $\operatorname{Re} s > 1/2$: if $p$ is inert in $K$, then $G_p(s) = 1$; if $p$ is ramified in
$K$, then $G_p(s) = (1 + a p^{-s})(1 + b p^{-s})$ for some $a$, $b$ each equal to one of $\alpha_p$, $\beta_p$ or $0$, so that
$|a|, |b| \le \sqrt p$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): the conditions (C1) and (C2) of §3 (p. 314), as used in §3.5.
