# Symmetric stabilization maps

Let $V$ be a left proper cellular symmetric monoidal model category, $C$ a left proper cellular $V$-model category with generating cofibrations $I$, and $T$ a cofibrant object of $V$. Write $Q$ for cofibrant replacement in $C$. For $n\ge 0$ and a cofibrant object $B$ of $C$, define the symmetric spectrum map

$$
s_n^B:F_{n+1}(B\otimes T)\longrightarrow F_n B
$$

by adjunction with evaluation in degree $n+1$. Its adjoint is the inclusion of the summand indexed by the identity permutation in

$$
B\otimes T\longrightarrow (F_n B)_{n+1}
=\coprod_{\pi\in\Sigma_{n+1}}(B\otimes T).
$$

The localizing set $S_T$ uses $s_n^{QA}$ for all integers $n\ge 0$ and all sources and targets $A$ of arrows of $I$.

## Depends on

- [Cellular generating families](../cellular-generators.md)
- [Free symmetric spectra and evaluation](free-evaluation.md)
- [Cofibrant replacement data](../../../cofibrant-and-fibrant-replacement-data/cofibrant-replacement-data.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §7, standing hypotheses on p. 30, Definition 7.7 and Theorem 7.8, p. 32.
