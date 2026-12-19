# An integrable bound for radial projection derivatives

**Lemma.** Let $n\ge 2$ be an integer and $B=\{x\in\mathbb{R}^n:|x|<1\}$, where $|\cdot|$ is the Euclidean norm. For $x=(x_1,\ldots,x_n)\in B\setminus\{0\}$, set $P_j(x)=x_j/|x|$ for $1\le j\le n$. Each $P_j$ is continuously differentiable on $B\setminus\{0\}$, and its classical partial derivative in coordinate $i$ is

$$
\partial_i P_j(x)=\frac{\delta_{ij}}{|x|}-\frac{x_i x_j}{|x|^3},\qquad |\partial_i P_j(x)|\le \frac{2}{|x|}\qquad (1\le i,j\le n),
$$

where $\delta_{ij}=1$ if $i=j$ and $0$ otherwise. For every $1\le p<n$, the majorant $x\mapsto 2/|x|$ and hence each $\partial_i P_j$ belong to $L^p(B)$ with respect to Lebesgue measure when extended by zero at the origin.

## Proof

Off the origin, $|x|$ is the square root of the positive polynomial $\sum_{k=1}^n x_k^2$, so it is continuously differentiable and nonzero there. Thus $P_j$ is continuously differentiable there as well. Differentiating $|x|^2=\sum_{k=1}^n x_k^2$ gives $\partial_i|x|=x_i/|x|$. By the quotient rule,

$$
\partial_i P_j(x)=\frac{\delta_{ij}|x|-x_j(x_i/|x|)}{|x|^2}=\frac{\delta_{ij}}{|x|}-\frac{x_i x_j}{|x|^3}.
$$

Since $|x_i|$ and $|x_j|$ are each at most $|x|$, each term has absolute value at most $1/|x|$.

To show that $x\mapsto 2/|x|$ belongs to $L^p(B)$, integrate in polar coordinates. With $\sigma_{n-1}$ denoting the surface area of the unit sphere,

$$
\int_{B\setminus\{0\}}\left(\frac{2}{|x|}\right)^p\,dx
=2^p\sigma_{n-1}\int_0^1 r^{n-1-p}\,dr<\infty,
$$

because $n-1-p>-1$. The origin has measure zero, so assigning zero there does not affect these integrals. The pointwise bound then gives $\partial_i P_j\in L^p(B)$ for every $i,j$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §2.6, [Example 2.40, p. 60](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63), coordinate derivative formula and $L^p$ integrability assertion.
