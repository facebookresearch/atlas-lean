# Compact and bounded-set tests for local $L^p$

Fix $n\ge1$ and $1\le p<\infty$. For a Lebesgue-measurable $f$ on an open $\Omega\subseteq\mathbb R^n$, membership in $L^p_{\rm loc}(\Omega)$ means that $\int_K |f|^p\,dx<\infty$ for every compact $K\subseteq\Omega$.

On $\Omega=\mathbb R^n$, the following are equivalent:

1. $f\in L^p_{\rm loc}(\mathbb R^n)$.
2. $\int_{B(0,R)} |f|^p\,dx<\infty$ for each $0<R<\infty$.
3. $\int_A |f|^p\,dx<\infty$ for each bounded Lebesgue-measurable $A\subseteq\mathbb R^n$.

## Remarks

The source's claims beyond the statement above. Remark 1.64(4), p. 32, distinguishes finiteness on each test set from uniform control across all such sets. Example 1.63(4), p. 31, shows that $f(x)=|x|^{-n/p}$ on $B(0,1)\setminus\{0\}$ is in $L^p_{\rm loc}$ but not in $L^p$ there when $1<p<\infty$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026; 153-page author PDF, SHA-256 prefix `c0d0ddb237bb`), [§1.8, Remarks 1.64(3–4), p. 32](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=35); [Definition 1.62 and Example 1.63(4), p. 31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=34).

## Related topics

- [Characterization of $L^p$ membership via truncated integrals](truncated-integrals/mem-lp-iff-i-sup-lintegral-icc-inter-lt.md): the global membership criterion asks for a uniform bound on the truncation integrals.
- [Mem Lp Loc](../../../Biology/pattern-formation/morphogen-gradients-and-the-french-flag-model/part-03/morphogen-gradients-with-nonlinear-degradation/mem-lp-loc.md): the compact-set definition for $p=2$ on the real line; it does not state the bounded-set equivalence in arbitrary dimension.
