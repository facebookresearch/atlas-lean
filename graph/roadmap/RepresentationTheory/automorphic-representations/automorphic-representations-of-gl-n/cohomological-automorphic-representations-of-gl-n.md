# Cohomological automorphic representations of GLₙ

Fix a number field $F$ and an automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$, with archimedean components $\pi_v$ as in the [tensor product theorem](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md). For an archimedean place $v$, let $K_v$ be the maximal compact subgroup of $\mathrm{GL}_n(F_v)$ with respect to which automorphic forms are defined, let $\mathfrak{g}_v$ be the complexified Lie algebra of $\mathrm{GL}_n(F_v)$, and let $V_v$ be the [$(\mathfrak{g}_v, K_v)$-module](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/harish-chandra-modules.md) underlying $\pi_v$.

- $\pi_v$ is *cohomological* if there are a finite-dimensional complex representation $U$ of $\mathrm{GL}_n(F_v)$ that is algebraic as a representation of the real algebraic group $\mathrm{Res}_{F_v/\mathbb{R}}\mathrm{GL}_n$, whose real points are $\mathrm{GL}_n(F_v)$, and an integer $i \ge 0$ such that the relative Lie algebra cohomology $H^i(\mathfrak{g}_v, K_v; U \otimes V_v)$ is nonzero. For real $v$ such a $U$ is the restriction to $\mathrm{GL}_n(\mathbb{R})$ of an [algebraic representation](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md) of $\mathrm{GL}_n(\mathbb{C})$. For complex $v$, after an isomorphism $F_v \cong \mathbb{C}$ is fixed, it is a representation whose matrix coefficients, in a basis, are polynomials in the entries $g_{ij}$ of $g$, their complex conjugates $\bar g_{ij}$, $\det(g)^{-1}$ and $\overline{\det(g)}^{-1}$; holomorphic, antiholomorphic and mixed representations are all allowed, and the condition does not depend on the isomorphism fixed.
- $\pi$ is *cohomological* if $\pi_v$ is cohomological at every archimedean place $v$.

## Remarks

The source's claims beyond the statement above. Every cohomological automorphic representation is C-algebraic in the sense of the page on [algebraic and regular representations](algebraic-and-regular-automorphic-representations-of-gl-n.md) (Buzzard and Gee, Lemma 7.2.2, p. 37, for any connected reductive group).

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for automorphic representations and the maximal compact subgroup $K_v$
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md)
- [Harish-Chandra modules](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/harish-chandra-modules.md), for $(\mathfrak{g}, K)$-modules
- [Algebraic representations of the general linear group](../../lie-and-topological-representations/schur-weyl-duality/algebraic-representation.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the relative Lie algebra cohomology $H^i(\mathfrak{g}, K; V)$ of a $(\mathfrak{g}, K)$-module $V$, from a source that defines it, and links it under Depends on.

## Sources

- K. Buzzard and T. Gee, "The conjectural connections between automorphic representations and Galois representations", in *Automorphic Forms and Galois Representations*, Cambridge University Press, 2014, pp. 135–187, https://doi.org/10.1017/CBO9781107446335.006 (not read; unverified); read in arXiv:1009.0785v3 (2015), https://arxiv.org/abs/1009.0785v3, the authors' version with the same title, whose locators are given: Definition 7.2.1 (§7.2, p. 37), stated there for any connected reductive group, with the convention of §2.3 (pp. 13–14) that a representation of $G(k)$ for a field $k \cong \mathbb{C}$ is regarded as a representation of the real points of the restriction of scalars of $G$ from $k$ to $\mathbb{R}$, and Lemma 7.2.2 with its proof (p. 37).
