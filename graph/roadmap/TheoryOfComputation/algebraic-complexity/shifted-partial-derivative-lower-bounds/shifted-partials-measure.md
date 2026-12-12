# The dimension of shifted partial derivatives

For a field $\mathbb{F}$, $f \in \mathbb{F}[x_1, \dots, x_n]$ and integers $k, \ell \ge 0$, let $\partial^{=k} f$ be the set of all $k$-th order partial derivatives $\partial^{\alpha} f$ with $|\alpha| = k$, and $\mathbf{x}^{=\ell}$ the set of monic monomials of degree exactly $\ell$. The **shifted partials measure** is

$$
\mathrm{SP}_{k,\ell}(f) = \dim_{\mathbb{F}} \operatorname{span}\bigl\{\, m \cdot g \;:\; m \in \mathbf{x}^{=\ell},\ g \in \partial^{=k} f \,\bigr\}.
$$

The partial derivatives are ordinary formal partial derivatives, not Hasse derivatives, also in positive characteristic; for $k = 0$ the only derivative is $f$ itself, and an empty spanning family spans $0$.

## Remarks

The source's claims beyond the statement above. For this measure, [$\mathrm{SP}_{k,\ell}(f + g) \le \mathrm{SP}_{k,\ell}(f) + \mathrm{SP}_{k,\ell}(g)$](shifted-partials-dim-add-le.md), and [for $f$ homogeneous of degree $d$, $\mathrm{SP}_{k,\ell}(f) \le \binom{n + \ell + d - k - 1}{n - 1}$](shifted-partials-dim-le-choose.md), with subtraction in $\mathbb N$; for $k > d$ the measure is [zero](shifted-partials-dim-eq-zero-of-degree-l.md).

## Sources

- N. Kayal, "An exponential lower bound for the sum of powers of bounded degree polynomials", ECCC TR12-081 (2012).
- A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, "Approaching the chasm at depth four", Journal of the ACM 61 (2014); CCC (2013).
- R. Saptharishi, "A survey of lower bounds in arithmetic circuit complexity", version 9 (2021), github survey.
