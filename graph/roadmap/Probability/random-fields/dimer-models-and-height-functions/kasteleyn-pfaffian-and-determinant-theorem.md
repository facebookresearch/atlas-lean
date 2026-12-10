# Kasteleyn's Pfaffian and determinant theorem for planar dimer models

For any finite connected planar weighted graph $G$ on an even number of vertices with real Kasteleyn matrix $K$, the dimer partition function equals $|\operatorname{Pf}(K)| = \sqrt{|\det(K)|}$, and for bipartite planar graphs with a complex Kasteleyn weighting it equals $|\det(K_{W,B})|$.

Let $G = (V, E)$ be a finite connected planar simple graph embedded in $\mathbb{R}^2$ with $|V| = 2n$ ($n \ge 1$) and positive edge weights $\mathrm{wt} : E \to (0, \infty)$.

1. **General planar Pfaffian and determinant identity:** If $K$ is the $2n \times 2n$ real skew-symmetric Kasteleyn matrix associated to a Kasteleyn (clockwise-odd) orientation of $G$, then every nonzero term in the Pfaffian expansion

$$
\operatorname{Pf}(K) = \frac{1}{2^n n!} \sum_{\sigma \in S_{2n}} \operatorname{sgn}(\sigma) \prod_{j=1}^n K_{\sigma(2j-1), \sigma(2j)}
$$

corresponds to a perfect matching $M \in \mathcal{M}(G)$ and carries the same sign, so that

$$
Z(G, \mathrm{wt}) = \bigl|\operatorname{Pf}(K)\bigr| = \sqrt{\bigl|\det(K)\bigr|}.
$$

2. **Bipartite complex determinant reduction:** If $G$ is bipartite with bipartition $V = W \sqcup B$ ($|W| = |B| = n$) and $\phi : E \to S^1$ satisfies the bipartite Kasteleyn face condition, then every nonzero permutation term in $\det(K_{W,B})$ carries the same complex phase, giving

$$
Z(G, \mathrm{wt}) = \bigl|\det(K_{W,B})\bigr| = \sqrt{\bigl|\det(K)\bigr|},
$$

where $K$ is the corresponding $2n \times 2n$ complex skew-symmetric matrix with blocks $K_{W,B}$ and $-K_{W,B}^\top$.

## Depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md)
- [Existence of a Kasteleyn orientation on every finite planar graph](existence-of-kasteleyn-orientation.md)

## Proof depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md)
- [Existence of a Kasteleyn orientation on every finite planar graph](existence-of-kasteleyn-orientation.md)

## Sources

- P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer arrangements on a quadratic lattice*, Physica 27 (1961), 1209–1225, [ScienceDirect](https://doi.org/10.1016/0031-8914(61)90063-5), Section 3.
- P. W. Kasteleyn, *Dimer statistics and phase transitions*, J. Math. Phys. 4 (1963), 287–293, [AIP](https://doi.org/10.1063/1.1703953), Section 2.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 3.
