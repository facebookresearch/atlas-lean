# Asymptotic spherical code rate

For a real cutoff $s$, the *asymptotic spherical code rate* is

$$
R(s)=\limsup_{n\to\infty}\frac{\log_2 M(n,s)}{n},
$$

the limsup over natural $n$, where $M(n,s) \in \mathbb N\cup\{\infty\}$ is the [spherical code maximum](spherical-code-maximum.md), the supremum of the sizes of finite sets of unit vectors in $\mathbb R^n$ any two distinct of which have inner product at most $s$. Here $M(n,s)$ is converted to a natural number, $\infty$ becoming $0$, before taking the logarithm; the logarithm of $0$ is taken to be $0$, and so is the term at $n = 0$.

## Remarks

The pinned definitions (`ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, lines 151–163 for codes and the maximum, lines 239–244 for the rate) define the code size maximum and the rate this way. The definition makes no assertion of convergence or boundedness of the sequence. For $0<s<1$, positive separation makes $M(n,s)$ [finite](spherical-code-maximum-lt-top.md), and for $n>0$ it is [positive](spherical-code-maximum-pos.md). The kissing number uses $s=1/2$.

## Sources

- [Pinned code and maximum definitions](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L151-L163)
- [Pinned rate definition](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
