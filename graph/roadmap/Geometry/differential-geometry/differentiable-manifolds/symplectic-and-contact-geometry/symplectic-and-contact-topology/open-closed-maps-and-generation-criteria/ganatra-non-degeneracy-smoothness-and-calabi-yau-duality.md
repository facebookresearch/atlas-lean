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

## Proof depends on

- [Abouzaid's split-generation criterion](abouzaid-split-generation-criterion.md)
- [Smooth Calabi–Yau structures and Van den Bergh duality](../hochschild-calculus-and-calabi-yau-structures/smooth-calabi-yau-structures-and-van-den-bergh-duality.md)
- [The Cardy relation for open–closed and closed–open maps](cardy-relation-for-open-closed-maps.md)

## Expansion

Decomposing Ganatra's theorems into intermediate results requires:

- **Resolution of the diagonal bimodule:** constructing the two-pointed open–closed map and the bimodule homotopy from $\mathcal B_\Delta$ to a finite cone of Yoneda bimodules $\mathcal Y^l \otimes \mathcal Y^r$ using a preimage of $\mathbf 1$ under $[\mathcal{OC}]$ (Ganatra 2012 Theorem 1.2);
- **Two-output disk operations $\mathcal{CY} : \mathcal W \to \mathcal W^![n]$:** building the moduli spaces of disks with two non-adjacent outgoing boundary punctures and verifying the bimodule $A_\infty$-relations;
- **Surjectivity of $[\mathcal{OC}]$ and injectivity of $[\mathcal{CO}]$:** deducing surjectivity of $[\mathcal{OC}]$ from the module law $[\mathcal{OC}](\iota_{[\mathcal{CO}](\alpha)}(\sigma)) = \alpha \cdot \mathbf 1 = \alpha$ and combining with the generalized Cardy relation to prove both maps are isomorphisms;
- **$S^1$-equivariant lift to negative cyclic homology:** upgrading $\mathcal{CY}$ to a cyclic Calabi–Yau structure via $S^1$-equivariant open–closed maps (Ganatra 2023).

## Sources

- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, Theorems 1.1, 1.2, and 1.3, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- S. Ganatra, *Cyclic homology, $S^1$-equivariant Floer cohomology and Calabi–Yau structures*, Geom. Topol. 27 (2023), 3461–3652, Theorems 1.1–1.4, [doi:10.2140/gt.2023.27.3461](https://doi.org/10.2140/gt.2023.27.3461).
