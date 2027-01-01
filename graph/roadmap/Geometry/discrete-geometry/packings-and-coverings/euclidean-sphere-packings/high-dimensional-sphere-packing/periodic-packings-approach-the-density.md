# Periodic packings approach the greatest packing density

Let $d\ge1$ and let $\Delta_d$ be the supremum of the upper densities of sphere packings in $\mathbb R^d$, as the page [upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md) defines them. A packing is **periodic** when it is the union of the translates of a lattice $\Lambda\subset\mathbb R^d$ by finitely many vectors $v_1,\dots,v_N$ such that $v_i-v_j\notin\Lambda$ for all distinct indices $i\ne j$.

For every $\varepsilon>0$ there is a periodic packing in $\mathbb R^d$ whose upper density is at least $\Delta_d-\varepsilon$. So an upper bound proved for every periodic packing is an upper bound for $\Delta_d$.

The source works with its own density, the limsup over radii of the supremum over centers of the occupied fraction, and with the maximum $\Delta$ it attains. The two notions meet here: the folder's upper density takes the ratio on balls about the origin alone, so it is at most the source's, and therefore $\Delta_d$ is at most that maximum; conversely the source's periodic packing has a density, so its folder upper density equals it and is at least $\Delta-\varepsilon\ge\Delta_d-\varepsilon$.

## Depends on

- [Upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md)

## Expansion

Break the approximation down: state that the supremum of the upper densities is attained by a uniformly dense packing, that for such a packing the density is the limit of the occupied fraction of $rR$ for the fundamental parallelotope $R$ of any lattice, and that discarding the spheres meeting the boundary of $rR$ and repeating the remainder by $r\Lambda$ gives a periodic packing losing at most $\varepsilon$.

## Sources

- H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, read in [arXiv:math/0110009v3](https://arxiv.org/abs/math/0110009v3) of 3 September 2003, which carries the pagination of the published version: Appendix A, pp. 708–709, where the upper density is defined with a supremum over centers, the supremum of all upper densities is attributed to Groemer as attained by a uniformly dense packing, and periodic packings are shown to approximate the optimal density to any positive tolerance. Published as *Annals of Mathematics* 157 (2003), 689–714, <https://doi.org/10.4007/annals.2003.157.689>.
