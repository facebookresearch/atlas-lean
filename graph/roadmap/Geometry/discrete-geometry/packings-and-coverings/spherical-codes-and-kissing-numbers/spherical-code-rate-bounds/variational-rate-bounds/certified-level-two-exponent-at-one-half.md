# A certified level-two exponent at one half, as a statement

This is the statement that an explicit pair of arrays at level $2$ interlaces and certifies an exponent below $0.396605$ at the kissing cutoff $s=\tfrac12$. Precisely: let

$$
a=(0.090531,\ 0.000565957168637484,\ 0.00000249433171106134),\qquad
b=(0.00693131464159807,\ 0.0000438056170666568)
$$

be arrays of lengths $3$ and $2$, indexed from $0$. Then $(a,b)$ is [strictly interlacing](../../interlacing-and-spherical-code-objectives/interlacing.md) at level $r=2$, that is,

$$
a_0>b_0>a_1>b_1>a_2\ge0 ,
$$

and, with $\Gamma(a,b)$ the [spectral objective](../../interlacing-and-spherical-code-objectives/spectral-and-entropy-objectives/gamma.md) and $\Phi(a,b)$ the [entropy objective](../../interlacing-and-spherical-code-objectives/spectral-and-entropy-objectives/phi.md) of the pair,

$$
\tfrac12<2\Gamma(a,b)\qquad\text{and}\qquad\Phi(a,b)<0.396605<0.39661 .
$$

In the chain $a_0>b_0>a_1>b_1>a_2$ every comparison is strict, and $a_2\ge0$ is weak. Both bounds on $\Gamma$ and $\Phi$ are strict, and every decimal is exact.

These are the hypotheses $s<2\Gamma(a,b)$ and $\Phi(a,b)<B$ of [the eventual spherical code bound from a feasible interlacing](eventual-code-bound-from-a-feasible-interlacing.md) at the cutoff $s=\tfrac12$ of [kissing configurations](../kissing-configurations/is-spherical-code-half-iff.md), for every $B>0.396605$.

Each of the three facts (the interlacing, the bound on $\Gamma$, the bound on $\Phi$) is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`); the bound on $\Gamma$ is stated there in the form $0.00000212<2\Gamma(a,b)-\tfrac12$. The consequence for the kissing number is [the eventual kissing number bound](../kissing-configurations/kissing-number-bound-at-exponent-0-39661.md).

## Depends on

- [Strict interlacing](../../interlacing-and-spherical-code-objectives/interlacing.md)
- [Spectral objective](../../interlacing-and-spherical-code-objectives/spectral-and-entropy-objectives/gamma.md)
- [Entropy objective](../../interlacing-and-spherical-code-objectives/spectral-and-entropy-objectives/phi.md)

## Expansion

Break the statement into three certificates, each a possible child page. The interlacing is a chain of comparisons between the decimals. The bound on $\Gamma$ needs the exact rational Lagrange weights of the pair and rational lower bounds for the square roots $\sqrt{a_\ell(1+a_\ell)}$ at the three entries of $a$, and the comparison of twice the resulting sum with $\tfrac12$ (equivalently, of the sum with $\tfrac14$). The bound on $\Phi$ needs rational enclosures of $\log2$, of $\log(1+u)$ and of $\log$ of a power-of-two multiple of $u$ (from which $\log u$ follows) for every entry $u$ of $a$ and $b$, and the comparison of the resulting bound on $\Phi$ with $0.396605$.

## Sources

- Claimed statements in OpenAI's `openai/ten-proofs`, revision `94bc0feb`, file `MetricCodes.lean`, namespace `MetricCodes.Spherical.HigherHierarchy.Numerics`: [the arrays `kissingAmbient` and `kissingStabilizer`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L25372-L25376), [`kissing_interlacing`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L25396-L25402), [`kissing_spectral_certificate`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L25420-L25431) and [`kissing_entropy_certificate`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L25476-L25574).
