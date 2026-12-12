# Keating–Snaith random-matrix conjecture for moments of zeta

The Keating–Snaith conjecture predicts that for every real $k > 0$, the $2k$-th critical-line moment of $\zeta(s)$ satisfies $\frac{1}{T}\int_0^T |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt \sim f_{\mathrm{KS}}(k)\,a(k)\,(\log T)^{k^2}$, where $f_{\mathrm{KS}}(k) = G(1 + k)^2 / G(1 + 2k)$ arises from CUE characteristic polynomials.

This page states the Keating–Snaith moment conjecture for positive moments (Keating and Snaith 2000, equation (19)). For every real number $k > 0$, define the random-matrix constant via the Barnes $G$-function (satisfying $G(z + 1) = \Gamma(z) G(z)$ and $G(1) = 1$) by

$$
f_{\mathrm{KS}}(k) := \frac{G(1 + k)^2}{G(1 + 2k)},
\qquad
g_k := \Gamma(1 + k^2)\,f_{\mathrm{KS}}(k),
$$

which for every positive integer $k \in \mathbb{Z}_{\ge 1}$ evaluates explicitly to

$$
f_{\mathrm{KS}}(k) = \prod_{j=0}^{k-1} \frac{j!}{(j + k)!},
\qquad
g_k = (k^2)! \prod_{j=0}^{k-1} \frac{j!}{(j + k)!}.
$$

**Keating–Snaith conjecture.** For every real $k > 0$,

$$
\lim_{T \to \infty} \frac{1}{T (\log T)^{k^2}} \int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k} dt = f_{\mathrm{KS}}(k)\, a(k) = \frac{g_k\, a(k)}{\Gamma(1 + k^2)},
$$

where $a(k)$ is the arithmetic factor defined on [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md) (Keating and Snaith 2000, equation (5)). The conjecture agrees with the two known integer moments recorded by Keating and Snaith on p. 59 (Hardy–Littlewood for $k = 1$, Ingham for $k = 2$), where the limit equals $a(1)$ and $\frac{1}{12}\,a(2)$, since $f_{\mathrm{KS}}(1) = 1$ and $f_{\mathrm{KS}}(2) = \frac{1}{12}$. For $k = 3$ and $k = 4$ it predicts $g_3 = 42$ and $g_4 = 24024$, matching the earlier arithmetic conjectures of Conrey–Ghosh and Conrey–Gonek.

## Depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

None.

## Sources

- J. P. Keating and N. C. Snaith, *Random matrix theory and $\zeta(1/2 + it)$*, [Comm. Math. Phys. 214 (2000), 57–89](https://doi.org/10.1007/s002200000261), equations (4)–(5), (15)–(16), and (19), pp. 59–61.
