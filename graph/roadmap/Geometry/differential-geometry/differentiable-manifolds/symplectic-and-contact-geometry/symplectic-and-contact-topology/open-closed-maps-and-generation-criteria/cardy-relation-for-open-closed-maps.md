# The Cardy relation for open–closed and closed–open maps

Interpolating between the two boundary degenerations of a $1$-parameter family of pseudoholomorphic annuli proves the Cardy relation: composing the open–closed and closed–open maps agrees up to the dimension sign $(-1)^{n(n+1)/2}$ with the composition of the geometric coproduct and multiplication on Yoneda modules.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$, let $\mathcal B \subset \mathcal W(\widehat W)$ be a full $A_\infty$-subcategory, and let $K \in \operatorname{Ob}(\mathcal W(\widehat W))$.

1. **Geometric coproduct bimodule map $\Delta$:** Counting perturbed pseudoholomorphic disks with $k \ge 1$ incoming boundary punctures on objects of $\mathcal B$ and two adjacent outgoing boundary punctures meeting $K$ defines a degree-$n$ morphism of $(\mathcal B, \mathcal B)$-$A_\infty$-bimodules $\Delta : \mathcal B_\Delta \to \mathcal Y_K^l \otimes_{\mathbb K} \mathcal Y_K^r[n]$, which induces on Hochschild homology a map

$$
HH_*(\Delta) : HH_{*-n}(\mathcal B, \mathcal B) \longrightarrow HH_*(\mathcal B, \mathcal Y_K^l \otimes_{\mathbb K} \mathcal Y_K^r) \cong H^*(\mathcal Y_K^r \otimes_{\mathcal B} \mathcal Y_K^l).
$$

2. **Annulus Cardy relation (Abouzaid / Ganatra):** Up to the overall sign $(-1)^{n(n+1)/2}$, the following diagram commutes:

$$
[\mathcal{CO}^0_K] \circ [\mathcal{OC}] = (-1)^{\frac{n(n+1)}{2}} H^*(\mu) \circ HH_*(\Delta) : HH_{*-n}(\mathcal B, \mathcal B) \longrightarrow HW^*(K, K).
$$

More generally, replacing the adjacent-output coproduct by Ganatra's two-output Calabi–Yau bimodule map $\mathcal{CY} : \mathcal W \to \mathcal W^![n]$ gives the generalized Cardy identity $[\mathcal{CO}] \circ [\mathcal{OC}] = (-1)^{n(n+1)/2} [\bar\mu] \circ [\mathcal{CY}_\#] : HH_{*-n}(\mathcal W) \to HH^*(\mathcal W)$.

3. **Compact Mukai-pairing form:** For a compact smooth monotone or unobstructed Calabi–Yau symplectic manifold $(M, \omega)$ with $2c_1(M) = 0$ and Poincaré pairing $\langle \cdot, \cdot \rangle_{QH}$ on $QH^*(M)$, the Cardy relation equates the symplectic pairing of open–closed images with the categorical Mukai pairing on $HH_*(\mathcal F(M))$:

$$
\bigl\langle [\mathcal{OC}](\alpha), [\mathcal{OC}](\beta) \bigr\rangle_{QH} = (-1)^{\frac{n(n+1)}{2}} \langle \alpha, \beta \rangle_{\mathrm{Muk}}.
$$

## Depends on

- [The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$](open-closed-map-from-hochschild-homology.md)
- [The closed–open string map $\mathcal{CO} : QH^*(M)$ / $SH^*(W) \to HH^*(\mathcal F)$](closed-open-map-to-hochschild-cohomology.md)
- [Universal twisted complex criterion for split-generation](coproduct-bimodule-map-and-universal-twisted-complex.md)
- [Categorical Mukai pairing and Shklyarov's Riemann–Roch identity](../hochschild-calculus-and-calabi-yau-structures/mukai-pairing-on-hochschild-homology.md)

## Proof depends on

- [The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$](open-closed-map-from-hochschild-homology.md)
- [The closed–open string map $\mathcal{CO} : QH^*(M)$ / $SH^*(W) \to HH^*(\mathcal F)$](closed-open-map-to-hochschild-cohomology.md)
- [Universal twisted complex criterion for split-generation](coproduct-bimodule-map-and-universal-twisted-complex.md)
- [Categorical Mukai pairing and Shklyarov's Riemann–Roch identity](../hochschild-calculus-and-calabi-yau-structures/mukai-pairing-on-hochschild-homology.md)

## Expansion

An expansion of the Cardy relation separates into:

- **Moduli spaces of marked annuli:** constructing the compactified moduli space of annuli of modulus $r \in (0, \infty)$ with $k$ incoming boundary punctures on the outer circle and one outgoing puncture on the inner circle, whose $r \to \infty$ degeneration is a pair of disks joined at an interior node ($\mathcal{CO}_K \circ \mathcal{OC}$) and whose $r \to 0$ degeneration is a pair of disks joined at two boundary nodes ($\mu \circ \Delta$);
- **Consistent perturbation data and integrated maximum principle on annuli:** extending the sub-closed $1$-form and Liouville-rescaling weights across the family of annuli;
- **Determinant-line orientation comparison:** computing the exact sign $(-1)^{n(n+1)/2}$ comparing the two boundary orientations of the $1$-dimensional moduli space of annuli (Abouzaid 2010 §6; Ganatra 2012 §5.6).

## Sources

- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, Proposition 1.3 and §6 (The Cardy relation), [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, Theorem 1.3 (Generalized Cardy condition), [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- N. Sheridan, *Formulae in noncommutative Hodge theory*, J. Homotopy Relat. Struct. 15 (2020), 249–299, §5 (Mukai pairing and Cardy condition), [doi:10.1007/s40062-019-00251-2](https://doi.org/10.1007/s40062-019-00251-2).
