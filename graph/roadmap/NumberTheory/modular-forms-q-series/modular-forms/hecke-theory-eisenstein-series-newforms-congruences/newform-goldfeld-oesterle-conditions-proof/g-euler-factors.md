# Euler factors of $L(f \otimes \chi, s) / L(f \otimes \lambda, s)$

Let $f = \sum_{n \ge 1} a_n q^n$ be a normalized newform of weight $2$ and level $N$, let $\lambda$ be the
completely multiplicative function with $\lambda(p) = -1$ for every prime $p$, let $D$ be a fundamental
discriminant prime to $N$, $\chi(n) = \left(\frac{D}{n}\right)$, and let
$G(s) = L(f \otimes \chi, s) / L(f \otimes \lambda, s)$. Then $G$ is an Euler product $\prod_p G_p$ with

$$G_p(s) = \frac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}, \qquad |\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p,$$

that is, $G$ satisfies condition (C2) of Oesterlé's form of Goldfeld's criterion. Explicitly:

- for $p \nmid N$, with $1 - a_p X + p X^2 = (1 - \gamma_p X)(1 - \gamma'_p X)$, $(\alpha_p, \beta_p) = (\gamma_p, \gamma'_p)$ and
  $(\alpha'_p, \beta'_p) = (-\chi(p) \gamma_p, -\chi(p) \gamma'_p)$;
- for $p \mid N$, $(\alpha_p, \beta_p) = (a_p, 0)$ and $(\alpha'_p, \beta'_p) = (-\chi(p) a_p, 0)$.

In particular, for $p \mid D$ (so $p \nmid N$ and $\chi(p) = 0$), $G_p(s) = 1 + a_p p^{-s} + p^{1 - 2s}$.

By the [Euler product](../../petersson-inner-product-and-l-functions/l-functions-of-modular-forms/hecke-relations-and-euler-product-of-a-weight-two-newform.md) of $L(f, s)$ and the definition of the
[twist](../quadratic-twist-characterization.md) $f \otimes \chi$, whose coefficients are $a_n \chi(n)$ when $D$ is prime to $N$,
$L(f \otimes \chi, s)$ has the factor $(1 - \chi(p) a_p p^{-s} + \chi(p)^2 p^{1 - 2s})^{-1}$ at $p \nmid N$ and
$(1 - \chi(p) a_p p^{-s})^{-1}$ at $p \mid N$; the coefficients $a_n \lambda(n)$ of $L(f \otimes \lambda, s)$ are
multiplicative with the same recursion, so its factors are those of $L(f, s)$ with $a_p$ replaced by
$-a_p$. The quotient gives $G_p$. The bounds are $|\gamma_p| = |\gamma'_p| = \sqrt p$ for $p \nmid N$, as $a_p$ is real
with $|a_p| \le 2\sqrt p$, so that $\gamma_p$ and $\gamma'_p$ are complex conjugate with $\gamma_p \gamma'_p = p$, and $|a_p| \le 1$ for $p \mid N$.

## Depends on

- [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Twists of weight-two newforms by quadratic characters](../quadratic-twist-characterization.md), for $f \otimes \chi$

## Proof depends on

- [Hecke relations and Euler product of a weight-two newform on $\Gamma_0(N)$](../../petersson-inner-product-and-l-functions/l-functions-of-modular-forms/hecke-relations-and-euler-product-of-a-weight-two-newform.md), for the Euler product (2.1.1)
- [Hecke eigenvalues and Fricke sign of a weight-two newform](weight-two-newform-euler-product-and-sign.md), for $|a_p| \le 2\sqrt p$ and $a_p \in \{0, 1, -1\}$ at $p \mid N$
- [Twists of weight-two newforms by quadratic characters](../quadratic-twist-level.md), for the coefficients $a_n \chi(n)$ of $f \otimes \chi$
- [Local polynomial factorizations for Goldfeld's condition (C2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/goldfeld-euler-factor-shape.md), for the factorizations of the two local quotients with parameters of absolute value at most $\sqrt p$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, condition (C2) of §3, §§2.1–2.2 for the Euler product and the twists, and §4.1 (p. 319) for the factor at $p \mid D$, where Oesterlé prints $G_p(1) = 1 + a_p(f) + p$, which is $p$ times this page's value $G_p(1) = 1 + a_p/p + 1/p$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
