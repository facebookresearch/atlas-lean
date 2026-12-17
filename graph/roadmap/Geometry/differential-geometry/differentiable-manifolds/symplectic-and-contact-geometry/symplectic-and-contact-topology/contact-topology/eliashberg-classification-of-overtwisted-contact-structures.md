# Eliashberg's classification of overtwisted contact three-manifolds

On a closed oriented three-manifold, overtwisted contact structures satisfy a full $h$-principle: their isotopy classes are in bijection with homotopy classes of oriented two-plane fields.

Let $M$ be a closed oriented smooth $3$-manifold, and fix a standard overtwisted disk $\Delta \subset M$. Let $\operatorname{Cont}^{\mathrm{OT}}(M, \Delta)$ denote the space of positive co-oriented contact structures on $M$ that agree with the standard overtwisted germ on $\Delta$, and let $\operatorname{Distr}(M, \Delta)$ denote the space of all oriented smooth $2$-plane fields on $M$ agreeing with that germ on $\Delta$.

**Eliashberg's theorem (1989):** The inclusion

$$
\operatorname{Cont}^{\mathrm{OT}}(M, \Delta) \hookrightarrow \operatorname{Distr}(M, \Delta)
$$

is a weak homotopy equivalence. In particular:

1. Every homotopy class of oriented $2$-plane fields on $M$ contains an overtwisted contact structure.

2. Two overtwisted positive contact structures $\xi_0, \xi_1$ on $M$ are isotopic through contact structures if and only if they are homotopic as oriented $2$-plane fields.

(In all odd dimensions $2n+1 \ge 5$, Borman–Eliashberg–Murphy (2015) extended this full $h$-principle to overtwisted contact structures defined via higher-dimensional overtwisted disks.)

## Depends on

- [Gray's stability theorem](gray-stability-theorem.md)
- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)
- [Bennequin's theorem on the tightness of standard contact $\mathbb{R}^3$ and $S^3$](bennequin-tightness-of-standard-contact-r3-and-s3.md)

## Proof depends on

- [Gray's stability theorem](gray-stability-theorem.md)
- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)

## Expansion

- **Lutz twists and existence in dimension three:** The Lutz-twist construction gives an overtwisted contact representative in every homotopy class of oriented two-plane fields (Geiges, §4.3).
- **Elimination of singularities:** The Giroux–Eliashberg elimination lemma concerns the characteristic foliations of embedded surfaces.
- **Three-dimensional cell extensions:** The original proof uses a coarse triangulation and extension over the $1$-, $2$-, and $3$-cells, with the fixed overtwisted disk $\Delta$ outside the cell being deformed. Extension across the $3$-balls uses the flexibility of overtwisted neighborhoods (Eliashberg, §§2–3; Geiges, §4.7).
- **Higher-dimensional generalization:** In dimension three, the positive [cooriented almost contact data](cooriented-almost-contact-structure.md) on an oriented two-plane field form a contractible space: normalize the defining one-form with a metric, after which the positive area forms on the planes form a convex space. In the positive setting, this identifies the formal homotopy classes in Borman–Eliashberg–Murphy's Theorem 1.2 with those of oriented two-plane fields. Applying their result independently to the unmarked classical classification still requires a source proving that a neighborhood of a classical overtwisted disk contains a Borman–Eliashberg–Murphy model disk. Section 10 only sketches the direct comparison; its indirect argument uses Eliashberg's 1989 classification and so cannot supply an independent proof. Theorem 3.12 gives relative family extension with a model disk fixed; applying it to a prescribed classical germ separately requires a comparison of the fixed germs. The [fiberwise arc lemma](fiberwise-arcs-between-disjoint-balls.md) supplies embedded paths between the regions needing extension and balls carrying model disks. The remaining contact-geometric steps are the model germ on the piecewise smooth overtwisted disk in dimension $2n+1$ (§3.2), reduction to universal model holes (Proposition 3.10), production of disjoint balls carrying overtwisted disks (Proposition 3.8), making the paths transverse by the parametric transverse-path $h$-principle, forming ambient boundary connected sums (§5.1), and filling those sums (Proposition 3.11). The occurrence of plastikstufen in overtwisted manifolds and looseness of Legendrians with overtwisted complement are consequences discussed after Corollary 1.4, not steps in the extension proof.

## Sources

- Y. Eliashberg, *Classification of overtwisted contact structures on 3-manifolds*, Invent. Math. 98 (1989), 623–637, Theorem 1.6.1, [doi:10.1007/BF01393840](https://doi.org/10.1007/BF01393840).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Theorem 4.7.2 (Eliashberg's classification of overtwisted contact structures).
- M. S. Borman, Y. Eliashberg, and E. Murphy, *Existence and classification of overtwisted contact structures in all dimensions*, Acta Math. 215 (2015), 281–361, [doi:10.1007/s11511-016-0134-4](https://doi.org/10.1007/s11511-016-0134-4).
