# Linearity and quasiconvex subgroup separability of virtually special groups

Every virtually special group $G$ is linear over $\mathbb{Z}$, residually finite, virtually torsion-free, and virtually RFRS; moreover, convex-cocompact subgroups of a suitable finite-index subgroup $G_1$ (the fundamental group of a finite C-special cover) are virtual retracts of $G_1$, and, when $G$ is hyperbolic, every quasiconvex subgroup of $G$ is separable in $G$.

**Theorem (Haglund–Wise; Agol).** Let $G$ be a virtually special group (containing a finite-index subgroup $G_0 = \pi_1(X)$ for a compact special cube complex $X$). Then:

1. (**Linearity over $\mathbb{Z}$.**) $G$ embeds into $\mathrm{GL}_n(\mathbb{Z})$ for some $n \ge 1$; in particular, $G$ is residually finite and virtually torsion-free.
2. (**Virtual retracts and separability.**) Let $G_1 \le G_0$ be a finite-index subgroup that is the fundamental group of a finite C-special cover of $X$ with simplicial $1$-skeleton, as in the proof of Haglund–Wise's Corollary 7.4. Every subgroup $H \le G_1$ that acts cocompactly on a convex subcomplex of $\widetilde{X}$ is a virtual retract of $G_1$ (Haglund–Wise, Theorem 7.3), hence separable in $G_1$. When $G$ is word-hyperbolic, every quasiconvex subgroup $H \le G$ is separable in $G$ (Haglund–Wise, proof of Corollary 7.4 with Lemma 7.5).
3. (**Virtual RFRS.**) $G$ is virtually residually finite rationally solvable (RFRS), so when $G$ is the fundamental group of a closed irreducible $3$-manifold with **infinite fundamental group** (equivalently, aspherical — ruling out finite-fundamental-group manifolds such as $S^3$ and lens spaces), $G$ virtually fibers over $S^1$ by Agol's fibering criterion (2008).

## Expansion

1. **Integral linearity.** Realize each finite-graph right-angled Artin group as a finite-index subgroup of a right-angled Coxeter group using Davis–Januszkiewicz, obtain a faithful integral representation via the Tits representation as in Hsu–Wise, and induce the resulting representation of $G_0$ to $G$. Account for the residual-finiteness and virtual torsion-freeness consequences.
2. **Canonical completion, virtual retraction, and separability.** For a local isometry from a compact cube complex into a compact special cube complex, construct the finite cover in which the domain embeds as a cubical retract. Account for the finite C-special cover with simplicial $1$-skeleton, the virtual retraction for convex-cocompact subgroups there, and the passage from virtual retraction to separability in the relevant finite-index subgroup and in $G$. In the hyperbolic case, account for the passage from quasiconvexity to the cubical hypothesis and the return to $G$ (Haglund–Wise, Sections 6–7, Theorem 7.3, Corollary 7.4, Lemma 7.5, and Corollary 7.9).
3. **Virtual RFRS and virtual fibering.** The [RFRS definition](rfrs-group.md) specifies the tower, and the [normal-core criterion](rfrs-criterion-without-normality.md) reduces the construction to a tower without a normality requirement. Construct the reflection-cover tower in Agol's Theorem 2.2 and justify the finite-index passage to right-angled Artin groups in Corollary 2.3, which asserts virtual RFRS rather than RFRS of the entire group. Justify inheritance by subgroups, apply it to the intersection of $G_0$ with a finite-index RFRS subgroup of the ambient right-angled Artin group, and pass to virtual RFRS of $G$. Account separately for the virtual-fibering application, retaining the infinite-fundamental-group hypothesis and passing to an orientable cover when needed.

## Depends on


- [Local isometries of special cube complexes into RAAG Salvetti complexes](haglund-wise-special-embedding-into-raags.md)
- [Haglund–Wise special cube complexes](haglund-wise-special-cube-complex.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Residually finite rationally solvable groups](rfrs-group.md)

## Proof depends on


- [Local isometries of special cube complexes into RAAG Salvetti complexes](haglund-wise-special-embedding-into-raags.md)
- [Basic algebraic and algorithmic properties of CAT(0) groups](../cat-0-geometry-and-flat-torus/cat0-group-basic-properties.md)
- [RFRS criterion without normality](rfrs-criterion-without-normality.md)
- [Restricting a finite-index subgroup](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/restricting-a-finite-index-subgroup.md)
- [Indices multiply along a subgroup chain](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/indices-multiply-along-a-subgroup-chain.md)

## Sources

- Frédéric Haglund and Daniel T. Wise, *Special cube complexes*, Geometric and Functional Analysis 17 (2008), 1551–1620, [DOI 10.1007/s00039-007-0629-4](https://doi.org/10.1007/s00039-007-0629-4), Sections 6–7 (Theorem 7.3, Corollary 7.4, Lemma 7.5 and Corollary 7.9).
- Michael W. Davis and Tadeusz Januszkiewicz, *Right-angled Artin groups are commensurable with right-angled Coxeter groups*, Journal of Pure and Applied Algebra 153 (2000), 229–235, [DOI 10.1016/S0022-4049(99)00175-9](https://doi.org/10.1016/S0022-4049%2899%2900175-9).
- Tim Hsu and Daniel T. Wise, *On linear and residual properties of graph products*, Michigan Mathematical Journal 46 (1999), 251–259, [DOI 10.1307/mmj/1030132408](https://doi.org/10.1307/mmj/1030132408).
- Ian Agol, *Criteria for virtual fibering*, Journal of Topology 1 (2008), 269–284, [DOI 10.1112/jtopol/jtn003](https://doi.org/10.1112/jtopol/jtn003).
