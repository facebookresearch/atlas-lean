# Bilinear systems and their growth rate

A bilinear system is a bilinear map on $\mathbb R^d$ with a starting vector; combining $n$ copies of the vector by $n-1$ applications of the map in all bracketings gives finitely many vectors, and, when the operation and seed are nonnegative as described below, the growth rate is the limit superior of the $n$-th root of their largest entry.

A *bilinear system* $(*,s)$ consists of a bilinear map $*:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$, where $d$ is a positive integer, and a *starting vector* $s\in\mathbb R^d$. Its coefficients $c_{ijk}$, the $k$-th entries of the products $e_i*e_j$ of standard basis vectors, give $(x*y)_k=\sum_{i=1}^d\sum_{j=1}^d c_{ijk}\,x_iy_j$ for all $x,y\in\mathbb R^d$ and $1\le k\le d$. Its data are *rational* exactly when all these coefficients and all seed entries are the real images of rational numbers. A *combination of $n$ instances of $s$* is any vector obtained from $n$ copies of $s$ under a full binary bracketing, for $n\ge1$. Each such bracketing has $n$ leaves and $n-1$ internal nodes, one per application of $*$; for $n=4$ these are $s*(s*(s*s))$, $s*((s*s)*s)$, $(s*s)*(s*s)$, $(s*(s*s))*s$ and $((s*s)*s)*s$. For every $n\ge 1$ the combinations of $n$ instances of $s$ form a finite nonempty set; let $g(n)$ be the largest of their entries. The system *can produce a zero vector* exactly when some combination of a positive number of copies of $s$ is the zero vector.

In the *nonnegative setting* the map sends every pair of nonnegative vectors to a nonnegative vector and $s$ is nonnegative; equivalently, the coefficients $c_{ijk}$ and the entries of $s$ are nonnegative. Then the roots $\sqrt[n]{g(n)}$ are bounded above, and the *growth rate* of the system,

$$
\lambda=\limsup_{n\to\infty}\sqrt[n]{g(n)} ,
$$

is a nonnegative real number. In the *positive setting*, where moreover every entry of $s$ is strictly positive, the sequence of roots converges to $\lambda$. No positivity beyond nonnegativity is required of the coefficients.

## Related topics

- [Bilinear system](../../bilinear-systems-and-their-growth-rate/system.md): a bilinear operation on a finite-dimensional real coordinate space and its starting vector.
- [Growth rate](../../bilinear-systems-and-their-growth-rate/growth-rate.md): the upper limit of the roots of the largest coordinates in the nonnegative setting.
- [Producing zero](../../bilinear-systems-and-their-growth-rate/can-produce-zero.md): some nonempty bracketing of copies of the seed evaluates to zero.

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", *Theoretical Computer Science* 1056, 2025, article 115515, doi:[10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); arXiv:2201.09850v3 ([arXiv](https://arxiv.org/abs/2201.09850v3)), §1 for the definitions and its discussion of convergence in the positive setting.
