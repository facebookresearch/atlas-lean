# Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation

Any cohomologically unital $A_\infty$ quasi-equivalence induces a triangulated equivalence of split-closed derived categories, and a full subcategory split-generates $D^\pi(\mathcal A)$ precisely when every object's Yoneda module is a summand of a twisted complex built from that subcategory.

Let $\mathcal A$ and $\mathcal B$ be cohomologically unital $A_\infty$-categories over a field $\mathbb K$.

1. **Functoriality and quasi-equivalence invariance:** Every cohomologically unital $A_\infty$-functor $\mathcal F : \mathcal A \to \mathcal B$ extends canonically to a cohomologically unital $A_\infty$-functor $\Pi\operatorname{Tw}(\mathcal F) : \Pi\operatorname{Tw}(\mathcal A) \to \Pi\operatorname{Tw}(\mathcal B)$, inducing an exact triangulated functor $D^\pi(\mathcal F) : D^\pi(\mathcal A) \to D^\pi(\mathcal B)$. If $\mathcal F$ is a quasi-equivalence (or more generally, cohomologically full and faithful with image split-generating $\mathcal B$), then $D^\pi(\mathcal F)$ is an equivalence of triangulated categories.

2. **Split-generation:** A full $A_\infty$-subcategory $\mathcal G \subset \mathcal A$ **split-generates** $\mathcal A$ if the smallest full triangulated subcategory of $D^\pi(\mathcal A)$ containing $\operatorname{Ob}(\mathcal G)$ and closed under isomorphism and direct summands is all of $D^\pi(\mathcal A)$. Equivalently, for every object $K \in \operatorname{Ob}(\mathcal A)$, its right Yoneda module $\mathcal Y_K^r$ is a direct summand in $H^0(\operatorname{mod}(\mathcal A))$ of a finite twisted complex built from representable modules $\mathcal Y_G^r$ with $G \in \operatorname{Ob}(\mathcal G)$, and the inclusion $\mathcal G \hookrightarrow \mathcal A$ induces a triangulated equivalence $D^\pi(\mathcal G) \xrightarrow{\sim} D^\pi(\mathcal A)$.

## Depends on

- [Homotopy idempotents and the split-closed derived category $D^\pi(\mathcal A)$](a-infinity-homotopy-idempotents-and-split-closed-derived-category.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Proof depends on

- [Homotopy idempotents and the split-closed derived category $D^\pi(\mathcal A)$](a-infinity-homotopy-idempotents-and-split-closed-derived-category.md)
- [The $A_\infty$-Yoneda embedding and strictification](a-infinity-yoneda-embedding.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §4c (Lemma 4.8 and split-generation), [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, Lemma 1.4 and §7, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
