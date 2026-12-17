# A common pointwise limit given by slice integrals

Let $n\ge 1$ be an integer, and let $(w_k)_{k\ge 1}$ be a sequence of smooth real-valued functions on $\mathbb R^n$ that vanish outside a common bounded ball. Suppose $w_k\to w$ in $L^1(\mathbb R^n)$ and, with $d_k=w_{k+1}-w_k$ and $\partial_j$ the ordinary partial derivative in coordinate $j$, suppose that

$$\sum_{k=1}^{\infty}\left(\|d_k\|_{L^1(\mathbb R^n)}+\sum_{j=1}^n\|\partial_j d_k\|_{L^1(\mathbb R^n)}\right)<\infty.$$

Define $v$ to be the pointwise limit of $(w_k)$ wherever that limit exists as a finite real number, and zero elsewhere. Then $v=w$ Lebesgue-almost everywhere. For each $i=1,\ldots,n$, let $e_i$ be the $i$th coordinate unit vector and equip $H_i=\{z\in\mathbb R^n:z_i=0\}$ with Lebesgue measure in the remaining coordinates, using unit mass on the singleton when $n=1$. For almost every $z\in H_i$, the functions $g_k(t)=w_k(z+t e_i)$ converge uniformly on $\mathbb R$ to $t\mapsto v(z+t e_i)$, and their ordinary derivatives $g_k'$ converge in $L^1(\mathbb R)$ to a function $h_{i,z}$ satisfying

$$v(z+t e_i)=\int_{-\infty}^{t}h_{i,z}(s)\,ds\qquad\text{for every }t\in\mathbb R.$$

All integrals and $L^1$ norms use Lebesgue measure.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Summable increments on almost every coordinate line](summable-coordinate-slice-increments.md)
- [Monotone convergence theorem with suprema](../../../integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Juha Kinnunen, "Sobolev Spaces", Aalto University lecture notes, 2026 edition, §2.6, forward proof of Theorem 2.36, definition of the pointwise representative and passage to the slice integral, pp. 56–58. https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf
