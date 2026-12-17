# Summable increments on almost every coordinate line

Let $n\ge 1$ be an integer, and let $(w_k)_{k\ge 1}$ be a sequence of smooth real-valued functions on $\mathbb R^n$ that vanish outside a common bounded ball. Set $d_k=w_{k+1}-w_k$ and write $\partial_j$ for the ordinary partial derivative in coordinate $j$. Assume, with all norms taken for Lebesgue measure, that

$$\sum_{k=1}^{\infty}\left(\|d_k\|_{L^1(\mathbb R^n)}+\sum_{j=1}^n\|\partial_j d_k\|_{L^1(\mathbb R^n)}\right)<\infty.$$

For each $i=1,\ldots,n$, let $e_i$ be the $i$th coordinate unit vector and let $H_i=\{z\in\mathbb R^n:z_i=0\}$. Equip $H_i$ with Lebesgue measure in the remaining coordinates, using unit mass on the singleton when $n=1$. Then for almost every $z\in H_i$,

$$\sum_{k=1}^{\infty}\int_{\mathbb R}\left(|d_k(z+t e_i)|+\sum_{j=1}^n|\partial_j d_k(z+t e_i)|\right)\,dt<\infty,$$

where the inner integrals use one-dimensional Lebesgue measure.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Monotone convergence theorem with suprema](../../../integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Product integral as an iterated integral](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- Juha Kinnunen, "Sobolev Spaces", Aalto University lecture notes, 2026 edition, §2.6, proof of Theorem 2.36, the summation of successive differences on coordinate lines, pp. 56–57. https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf
