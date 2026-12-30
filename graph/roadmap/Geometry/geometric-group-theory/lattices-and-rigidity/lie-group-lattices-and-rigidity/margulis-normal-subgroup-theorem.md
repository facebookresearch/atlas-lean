# Margulis normal subgroup theorem

Every normal subgroup $N$ of an irreducible lattice $\Gamma$ in a connected semisimple Lie group $G$ of real rank at least $2$ (with finite center and no compact factors) is either finite and central ($N \subseteq Z(G)$) or of finite index in $\Gamma$; in particular, $\mathrm{PSL}_n(\mathbb{Z})$ ($n \ge 3$) is just-infinite.

**Theorem (Margulis Normal Subgroup Theorem, 1978 — Margulis, Ch. IV, Theorem 4.9; Zimmer, Theorem 8.1.2).** Let $G$ be a connected semisimple real Lie group with finite center, no compact factors, and **real rank $\operatorname{rank}_{\mathbb{R}}(G) \ge 2$**, and let $\Gamma \le G$ be an irreducible lattice. Then for every normal subgroup $N \trianglelefteq \Gamma$, exactly one of the following holds:

1. $N$ is **finite** and contained in the center $Z(G)$; or
2. $N$ has **finite index** in $\Gamma$ ($[\Gamma : N] < \infty$).

In particular, for every integer $n \ge 3$, every nontrivial normal subgroup of $\mathrm{PSL}_n(\mathbb{Z})$ has finite index (and every infinite normal subgroup of $\mathrm{SL}_n(\mathbb{Z})$ has finite index), contrasting sharply with rank-$1$ lattices such as $\mathrm{PSL}_2(\mathbb{Z})$ or cocompact hyperbolic lattices, which admit infinite-index normal subgroups with infinite quotients.

## Expansion

Decompose Margulis's two-half proof (showing $\Gamma / N$ is both Kazhdan and amenable, hence finite) into:

1. **Property (T) of the quotient $\Gamma / N$**: if every simple factor of $G$ has Kazhdan's property (T), then $\Gamma$ (and hence every quotient $\Gamma / N$) has property (T); when $G$ has rank-$1$ factors without property (T) (for example $\mathrm{SO}(n, 1) \times \mathrm{SO}(m, 1)$), Margulis proves directly using the higher-rank factor structure that $\Gamma / N$ still has property (T) (Margulis 1991, Chapter IV, §3).
2. **Factor theorem for $G / P$**: classifying every measurable $\Gamma$-equivariant quotient of the Furstenberg boundary $G / P$ as $G / Q$ for a parabolic subgroup $Q \ge P$ (Margulis 1991, Chapter IV, Theorem 2.11).
3. **Amenability of $\Gamma / N$ when $N \not\subseteq Z(G)$**: since $\Gamma$ is Zariski dense in $G$ by Borel density and $N \trianglelefteq \Gamma$, the Zariski closure $\overline{N}^{\mathrm{Zar}}$ is a normal algebraic subgroup of $G$; because $N \not\subseteq Z(G)$ and $\Gamma$ is irreducible, $\overline{N}^{\mathrm{Zar}} = G$ (so $N$ is Zariski dense), which via the factor theorem forces $N$ to act ergodically on $G / P$ and yields an invariant mean on $\Gamma / N$ (so $\Gamma / N$ is amenable).
4. **Conclusion**: a discrete group that is both amenable and has Kazhdan's property (T) is finite, hence $[\Gamma : N] = |\Gamma / N| < \infty$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Center of a group](../../../../GroupTheory/group-basics/group-center.md)

## Proof depends on

- [Kazhdan's property (T) for almost simple algebraic groups of rank at least 2](../../kazhdan-property-t/property-t-for-higher-rank-simple-lie-groups.md)
- [Finite-covolume permanence of property (T)](../../kazhdan-property-t/finite-covolume-permanence-of-property-t.md)
- [Property (T) passes to quotients](../../kazhdan-property-t/property-t-passes-to-quotients.md)
- [Amenable groups with property (T) are compact](../../kazhdan-property-t/amenable-groups-with-property-t-are-compact.md)
- [Borel density theorem](borel-density-theorem.md)
- [Amenable group (Følner condition)](../../amenable-groups/is-amenable.md)
- [Finite index and finite coset spaces](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/finite-index-and-finite-coset-spaces.md), for the fourth expansion item.

## Sources

- G. A. Margulis, *Quotient groups of discrete subgroups and measure theory*, Functional Analysis and Its Applications 12 (1978), 295–305, [DOI 10.1007/BF01076383](https://doi.org/10.1007/BF01076383).
- G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 17, Springer, 1991, [DOI 10.1007/978-3-642-51445-6](https://doi.org/10.1007/978-3-642-51445-6), Chapter IV (Theorem 4.9) and Chapter VIII.
- Robert J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics 81, Birkhäuser, 1984, [DOI 10.1007/978-1-4684-9488-4](https://doi.org/10.1007/978-1-4684-9488-4), Chapter 8, Theorem 8.1.2.
