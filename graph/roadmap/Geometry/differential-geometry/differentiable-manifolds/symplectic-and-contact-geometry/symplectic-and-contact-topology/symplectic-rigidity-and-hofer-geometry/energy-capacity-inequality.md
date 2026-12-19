# Displacement energy and the Lalonde–McDuff energy–capacity inequality

The minimal Hofer energy required for a Hamiltonian diffeomorphism to displace a subset of a symplectic manifold from itself is bounded below by half the subset's Gromov width in general, and by the full Gromov width on Euclidean space and closed symplectic manifolds.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$) and let $U \subseteq M$ be a nonempty open subset. The **displacement energy** of $U$ in $(M, \omega)$ is

$$
e(U; M, \omega) = \inf\bigl\{\|\phi\|_H : \phi \in \operatorname{Ham}(M, \omega),\; \phi(U) \cap U = \emptyset\bigr\} \in [0, \infty],
$$

with the convention $\inf \emptyset = \infty$ if $U$ is non-displaceable.

1. **General energy–capacity inequality (Lalonde–McDuff, 1995):** For every nonempty open subset $U$ of an arbitrary symplectic manifold $(M, \omega)$,

    $$
    e(U; M, \omega) \ge \frac{1}{2}\,c_G(U, \omega).
    $$

2. **Sharp constant-$1$ bounds (Hofer 1990; Usher 2010):** On standard symplectic Euclidean space $(\mathbb R^{2n}, \omega_0)$ (Hofer 1990) and on every closed symplectic manifold $(M, \omega)$ (Usher 2010), the sharp inequality holds without the factor of $1/2$:

    $$
    e(U; M, \omega) \ge c_G(U, \omega).
    $$

## Depends on

- [Gromov width of a symplectic manifold](gromov-width.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)
- [Hofer's norm and bi-invariant pseudometric on $\operatorname{Ham}(M, \omega)$](hofer-norm-and-hofer-metric.md)

## Proof depends on

- [Gromov width of a symplectic manifold](gromov-width.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)
- [Hofer's norm and bi-invariant pseudometric on $\operatorname{Ham}(M, \omega)$](hofer-norm-and-hofer-metric.md)
- [Folded ball embedding from a disjoining hypersurface](folded-ball-embedding-from-disjunction.md)
- [Usher's displacement bound for the contractible-orbit Hofer–Zehnder capacity](usher-contractible-orbit-capacity-bound.md)

## Expansion


The [split-ball lemma](split-ball-embedding.md) isolates the planar construction in Lalonde–McDuff, §2, Lemma 2.1. The [folded embedding](folded-ball-embedding-from-disjunction.md) then puts a ball of capacity $c$ into a product with a disk of area $E+c/2+\varepsilon$, where $E$ is the area budget for the disjoining hypersurface. Product non-squeezing (Lalonde–McDuff, Theorem 1.4) gives $c\le E+c/2+\varepsilon$. The remaining geometric steps are to relate that area budget to Hofer length and to develop the doubled-ball argument for the Euclidean constant-$1$ bound (§2, Proposition 2.2). For closed manifolds, [Usher's bound](usher-contractible-orbit-capacity-bound.md) controls the stronger contractible-orbit Hofer–Zehnder capacity, which dominates Gromov width. His compact-subset supremum is no larger than the infimum over maps displacing all of $U$, since each such map displaces every compact subset of $U$ (§1). The spectral-invariant estimates behind Usher's bound remain to be expanded (§1.2 and §§2–4).

## Sources

- F. Lalonde and D. McDuff, *The geometry of symplectic energy*, Ann. of Math. 141 (1995), 349–371, Theorem 1.1, [doi:10.2307/2118524](https://doi.org/10.2307/2118524).
- H. Hofer, *On the topological properties of symplectic maps*, Proc. Roy. Soc. Edinburgh Sect. A 115 (1990), 25–38, [doi:10.1017/S0308210500024549](https://doi.org/10.1017/S0308210500024549).
- M. Usher, *The sharp energy–capacity inequality*, Commun. Contemp. Math. 12 (2010), 457–473, Theorem 1.1, [doi:10.1142/S0219199710003889](https://doi.org/10.1142/S0219199710003889).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.3 (Energy–capacity inequality).
