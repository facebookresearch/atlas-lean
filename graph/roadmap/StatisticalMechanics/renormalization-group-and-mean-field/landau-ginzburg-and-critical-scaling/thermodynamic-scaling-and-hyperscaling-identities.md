# Critical-exponent scaling and hyperscaling identities

Widom's generalized homogeneity with two scaling dimensions $(y_t, y_h)$ expresses all six critical exponents in terms of $(y_t, y_h, d)$ and yields the four scaling and hyperscaling identities of Rushbrooke, Widom, Fisher, and Josephson.

Assume a $d$-dimensional system ($d \ge 1$) satisfies Widom's scaling hypothesis with scaling dimensions $y_t > 0$ and $0 < y_h < d$, where the scaling functions $f_s(\pm 1, \cdot)$ and $f_s(\cdot, 1)$ are twice continuously differentiable with nonvanishing leading derivatives where evaluated, and $G(x; t, 0)$ obeys correlation homogeneity with $G(x; 0, 0) \neq 0$.

**Theorem.**

1. (Exponents from scaling dimensions.) Choosing $b = |t|^{-1/y_t}$ (at $h = 0$) or $b = |h|^{-1/y_h}$ (at $t = 0$) yields all six critical exponents in terms of $(y_t, y_h, d)$:

$$
\alpha = 2 - \frac{d}{y_t}, \qquad \beta = \frac{d - y_h}{y_t}, \qquad \gamma = \frac{2 y_h - d}{y_t},
$$

$$
\delta = \frac{y_h}{d - y_h}, \qquad \nu = \frac{1}{y_t}, \qquad \eta = d + 2 - 2 y_h.
$$

2. (Scaling and hyperscaling identities.) Eliminating $(y_t, y_h)$ produces four exact identities:

$$
\alpha + 2\beta + \gamma = 2 \quad \text{(Rushbrooke)}, \qquad \gamma = \beta(\delta - 1) \quad \text{(Widom)},
$$

$$
\gamma = (2 - \eta)\nu \quad \text{(Fisher)}, \qquad d\,\nu = 2 - \alpha \quad \text{(Josephson hyperscaling)}.
$$

The first three identities do not involve the spatial dimension $d$ explicitly and hold even for mean-field exponents ($0 + 2(1/2) + 1 = 2$, $1 = \frac{1}{2}(3 - 1)$, $1 = (2 - 0)(1/2)$). Hyperscaling $d\nu = 2 - \alpha$ matches mean-field exponents only at $d = 4$.

## Remarks

- *Heuristic explanation (renormalization group).* For $d > 4$ hyperscaling is expected not to hold because the quartic coupling $u$ is a dangerous irrelevant variable. This explanation concerns systems outside the hypothesis of the identities above and is not part of them.

## Depends on

- [Critical exponents and Widom's scaling hypothesis](critical-exponents-and-widom-scaling-hypothesis.md): definitions of $(\alpha, \beta, \gamma, \delta, \nu, \eta)$ and Widom homogeneity

## Proof depends on

- [Critical exponents and Widom's scaling hypothesis](critical-exponents-and-widom-scaling-hypothesis.md): differentiation of $f_s(t, h) = b^{-d} f_s(b^{y_t} t, b^{y_h} h)$ with respect to $t$ and $h$

## Sources

- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §3.4, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization Group*, CRC Press, 2018 (reprint of 1992 Addison-Wesley ed.), Chapter 9, §§9.1–9.5, [doi:10.1201/9780429493492](https://doi.org/10.1201/9780429493492).
- M. E. Fisher, "Correlation functions and the critical region of simple fluids", *Journal of Mathematical Physics* 5 (1964), 944–962, [doi:10.1063/1.1704197](https://doi.org/10.1063/1.1704197).
- B. D. Josephson, "Inequality for the specific heat: I. Derivation", *Proceedings of the Physical Society* 92 (1967), 269–275, [doi:10.1088/0370-1328/92/2/301](https://doi.org/10.1088/0370-1328/92/2/301).
