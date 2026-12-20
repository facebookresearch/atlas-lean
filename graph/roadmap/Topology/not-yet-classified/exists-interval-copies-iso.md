# Splitting a persistence module into copies of a single interval

Let $W$ be a persistence
module of vector spaces over a field $k$, indexed by a linearly ordered set $T$. Let $I$ be a
nonempty interval in $T$: it contains every index between any two of its elements. Suppose
$W_t=0$ for $t\notin I$ and the structure map $W_s\to W_t$ is invertible whenever $s\le t$ in
$I$. Fix $r\in I$ and a basis $(b_i)_{i\in B}$ of $W_r$. There is an isomorphism of persistence
modules

$$
\bigoplus_{i\in B} k_I\;\cong\; W
$$

that sends $1$ in the $i$-th summand at $r$ to $b_i$. Each copy of $k_I$ is $k$ on $I$ with
identity maps there, zero off $I$, and has zero maps across its boundary. The basis may be empty
or infinite.

## Sources

- M. B. Botnan and W. Crawley-Boevey, *Decomposition of persistence modules*, [arXiv:1811.08946v3, §2.1, p. 4](https://arxiv.org/pdf/1811.08946v3#page=4), for the definition of the rank-one interval module over a poset.
- J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*, [arXiv:1605.09726v4, Lemma 5.5 and proof, p. 16](https://arxiv.org/pdf/1605.09726v4#page=16), for the splitting of their block submodule of an exact pointwise finite-dimensional bimodule into block summands using a finite basis of its chosen complement. The result for any linearly ordered index, an arbitrary basis at a prescribed fibre, and the displayed normalization at that fibre is derived here.
