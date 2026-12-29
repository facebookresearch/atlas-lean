# Presentation of a free product of presented groups

Putting two presentations side by side, on disjoint sets of generators, presents the free product of the two presented groups.

Let $\alpha$ and $\beta$ be sets, let $R_1$ be a set of elements of the [free group](../../../../free-groups/free-group.md) $F(\alpha)$ and let $R_2$ be a set of elements of $F(\beta)$. In the free group $F(\alpha \sqcup \beta)$ on the disjoint union, let $R$ be the union of the images of $R_1$ and $R_2$ under the homomorphisms induced by the inclusions of $\alpha$ and $\beta$ into $\alpha \sqcup \beta$. Then the [group presented](../presented-group.md) by $\alpha \sqcup \beta$ and $R$ is isomorphic to the [free product](../../../../free-groups/free-products/free-product.md) $\langle \alpha \mid R_1 \rangle \ast \langle \beta \mid R_2 \rangle$, by the isomorphism sending each generator in $\alpha$ or $\beta$ to its class in the corresponding factor.

## Sources

- Mathlib, [`PresentedGroup.coprodPresentations`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PresentedGroup.lean#L240 "PresentedGroup.coprodPresentations").
