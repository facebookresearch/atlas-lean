# Quadratic Liouville model for an index-k handle

Let $n\ge 1$ and $0\le k\le n$ be integers. On $\mathbb R^{2n}$ use coordinates $(q_1,\ldots,q_n,p_1,\ldots,p_n)$ and the symplectic form $\omega_0=\sum_{i=1}^n dq_i\wedge dp_i$. Define

$$
f_k=\frac14\sum_{i=1}^{n-k}(q_i^2+p_i^2)+\sum_{i=n-k+1}^{n}\left(q_i^2-\frac12p_i^2\right),
$$

$$
Z_k=\frac12\sum_{i=1}^{n-k}(q_i\partial_{q_i}+p_i\partial_{p_i})+\sum_{i=n-k+1}^{n}(2q_i\partial_{q_i}-p_i\partial_{p_i}).
$$

Empty sums are zero. Then $Z_k$ is the Euclidean gradient of $f_k$ and satisfies $\mathcal L_{Z_k}\omega_0=\omega_0$, using the expanding Liouville convention. The origin is the only critical point of $f_k$; its Hessian is nondegenerate with exactly $k$ negative eigenvalues. Along the levels bounding the band $-1\le f_k\le 1$, the field points strictly into the band at $f_k=-1$ and strictly out at $f_k=1$. The lower level is empty when $k=0$.

## Depends on

- [Liouville domains and Weinstein domains](liouville-domains-and-weinstein-domains.md)

## Proof depends on

None.

## Sources

- A. Weinstein, "Contact surgery and symplectic handlebodies", Hokkaido Mathematical Journal 20 (1991), 241–251, doi:10.14492/hokmj/1381413841, Section 3, equations (2)–(4), p. 244; the paper uses the contracting Liouville convention.
