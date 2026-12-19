# Ganatra's smoothness, Calabi–Yau duality, and open–closed isomorphism theorems

If a Liouville manifold is non-degenerate—meaning finitely many Lagrangians hit the unit of symplectic cohomology under the open–closed map—then its wrapped Fukaya category is homologically smooth, carries a smooth $n$-Calabi–Yau structure, and both open–closed and closed–open maps are isomorphisms.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$ over a field $\mathbb K$. Call $W$ **non-degenerate** if there exists a finite collection of exact Lagrangian branes $\mathcal B \subset \mathcal W(\widehat W)$ such that $\mathbf 1 \in SH^0(\widehat W)$ lies in the image of $[\mathcal{OC}] : HH_{-n}(\mathcal B) \to SH^0(\widehat W)$.

1. **Homological smoothness:** If $W$ is non-degenerate, then $\mathcal W(\widehat W)$ is homologically smooth (its diagonal bimodule $\mathcal W_\Delta$ is resolved by finitely many Yoneda bimodules $\mathcal Y_{L_i}^l \otimes \mathcal Y_{L_j}^r$ with $L_i, L_j \in \mathcal B$).

2. **Non-compact (smooth) $n$-Calabi–Yau structure:** If $W$ is non-degenerate, there is a geometric bimodule quasi-isomorphism $\mathcal{CY} : \mathcal W(\widehat W) \xrightarrow{\sim} \mathcal W(\widehat W)^![n]$ (lifting to a smooth $n$-Calabi–Yau class in $HC^-_{-n}(\mathcal W(\widehat W))$ over $\operatorname{char}(\mathbb K) = 0$), inducing Van den Bergh duality $HH_{*-n}(\mathcal W(\widehat W), \mathcal M) \xrightarrow{\sim} HH^*(\mathcal W(\widehat W), \mathcal M)$ for every bimodule $\mathcal M$.

3. **Open–closed and closed–open isomorphisms:** If $W$ is non-degenerate, then both natural geometric maps

$$
HH_{*-n}(\mathcal W(\widehat W)) \xrightarrow{\;[\mathcal{OC}]\;} SH^*(\widehat W) \xrightarrow{\;[\mathcal{CO}]\;} HH^*(\mathcal W(\widehat W))
$$

are isomorphisms, compatible with ring and module structures.

## Depends on

- [Abouzaid's split-generation criterion](abouzaid-split-generation-criterion.md)
- [Smooth Calabi–Yau structures and Van den Bergh duality](../hochschild-calculus-and-calabi-yau-structures/smooth-calabi-yau-structures-and-van-den-bergh-duality.md)
- [Morita invariance of $A_\infty$ Hochschild cohomology and homology](../hochschild-calculus-and-calabi-yau-structures/morita-invariance-of-a-infinity-hochschild-invariants.md)
- [Ganatra's two-output disk map is a closed bimodule morphism](ganatra-two-output-disk-bimodule-morphism.md)

## Proof depends on

- [Abouzaid's split-generation criterion](abouzaid-split-generation-criterion.md)
- [Smooth Calabi–Yau structures and Van den Bergh duality](../hochschild-calculus-and-calabi-yau-structures/smooth-calabi-yau-structures-and-van-den-bergh-duality.md)
- [The Cardy relation for open–closed and closed–open maps](cardy-relation-for-open-closed-maps.md)
- [Split-generation of the geometric diagonal by product Lagrangians](ganatra-geometric-diagonal-split-generation.md)
- [The first-order Calabi–Yau map agrees with the quilt functor](ganatra-first-order-calabi-yau-quilt-comparison.md)
- [The equivariant Floer unit determines the smooth Calabi–Yau class](ganatra-equivariant-unit-calabi-yau-class.md)

## Expansion

The [geometric diagonal split-generation theorem](ganatra-geometric-diagonal-split-generation.md) gives the geometric input to smoothness. The [two-output disk construction](ganatra-two-output-disk-bimodule-morphism.md) defines the bimodule morphism, and the [first-order quilt comparison](ganatra-first-order-calabi-yau-quilt-comparison.md) identifies its objectwise components. Once ordinary open–closed is an isomorphism and the Hochschild preimage of the unit is nondegenerate, the [equivariant unit characterization](ganatra-equivariant-unit-calabi-yau-class.md) specifies the strong smooth class. The remaining steps are the quilt functor's fullness argument and its identification of closed–open, the module-law and generalized Cardy arguments for open–closed, and the chain-level constructions of cyclic open–closed and the equivariant unit lift.

## Sources

- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, Theorems 1.1, 1.2, and 1.3, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- S. Ganatra, *Cyclic homology, $S^1$-equivariant Floer cohomology and Calabi–Yau structures*, Geom. Topol. 27 (2023), 3461–3652, Theorems 1.1–1.4, [doi:10.2140/gt.2023.27.3461](https://doi.org/10.2140/gt.2023.27.3461).
