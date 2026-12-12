# Algebra and module compatibility of the closed–open and open–closed maps

The closed–open map is a unital homomorphism of graded algebras from symplectic (or quantum) cohomology to Hochschild cohomology, and the open–closed map is a homomorphism of modules over it that intertwines Connes' operator $B$ with the Batalin–Vilkovisky operator $\Delta$.

Let $(W, \lambda)$ be a $2n$-dimensional Liouville domain with completion $\widehat W$ and $2c_1(W) = 0$ (or a compact monotone/Calabi–Yau symplectic manifold $(M, \omega)$), and write $\mathcal F = \mathcal W(\widehat W)$ and $C^* = SH^*(\widehat W)$ (resp. $\mathcal F = \mathcal F(M)$ and $C^* = QH^*(M)$).

1. **Unital ring homomorphism:** The closed–open map $[\mathcal{CO}] : C^* \to HH^*(\mathcal F)$ is a unital homomorphism of graded algebras with respect to the pair-of-pants (resp. quantum) product on $C^*$ and the Hochschild cup product on $HH^*(\mathcal F)$:

$$
[\mathcal{CO}](\alpha \cdot \beta) = [\mathcal{CO}](\alpha) \cup [\mathcal{CO}](\beta), \qquad [\mathcal{CO}](\mathbf 1) = [\mathrm{id}_{\mathcal F}].
$$

In particular, for every object $K$, $[\mathcal{CO}^0_K](\mathbf 1) = [e_K] \in HF^0(K, K)$ (or $HW^0(K, K)$).

2. **Module homomorphism:** The open–closed map $[\mathcal{OC}] : HH_{*-n}(\mathcal F) \to C^*$ is a homomorphism of graded $C^*$-modules, where $C^*$ acts on $HH_{*-n}(\mathcal F)$ via $[\mathcal{CO}]$ and the Hochschild cap product $\iota$:

$$
[\mathcal{OC}]\bigl(\iota_{[\mathcal{CO}](\alpha)}(\sigma)\bigr) = \alpha \cdot [\mathcal{OC}](\sigma)
$$

for all $\alpha \in C^*$ and $\sigma \in HH_{*-n}(\mathcal F)$.

3. **Cyclic / BV compatibility:** The open–closed map intertwines Connes' operator $B$ on $HH_*(\mathcal F)$ with the Batalin–Vilkovisky operator $\Delta$ on $SH^*(\widehat W)$ (up to sign), lifting to a map from negative cyclic homology $HC^-_{*-n}(\mathcal F)$ to $S^1$-equivariant symplectic cohomology $SH^*_{S^1}(\widehat W)$.

## Depends on

- [The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$](open-closed-map-from-hochschild-homology.md)
- [The closed–open string map $\mathcal{CO} : QH^*(M)$ / $SH^*(W) \to HH^*(\mathcal F)$](closed-open-map-to-hochschild-cohomology.md)
- [Non-commutative calculus on Hochschild cohomology and homology](../hochschild-calculus-and-calabi-yau-structures/non-commutative-calculus-on-hochschild-homology-and-cohomology.md)

## Proof depends on

- [The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$](open-closed-map-from-hochschild-homology.md)
- [The closed–open string map $\mathcal{CO} : QH^*(M)$ / $SH^*(W) \to HH^*(\mathcal F)$](closed-open-map-to-hochschild-cohomology.md)
- [Non-commutative calculus on Hochschild cohomology and homology](../hochschild-calculus-and-calabi-yau-structures/non-commutative-calculus-on-hochschild-homology-and-cohomology.md)

## Expansion

Formalizing these compatibilities splits into:

- **Two-interior-puncture disk moduli:** constructing the $1$-parameter family of disks with two incoming interior punctures colliding in the interior (pair-of-pants product followed by $\mathcal{CO}$) versus approaching the boundary separately (cup product of two $\mathcal{CO}$ disks);
- **Unitality gluing:** gluing the rigid plane representing $\mathbf 1 \in SH^0(W)$ into the interior input of $\mathcal{CO}^0_K$ and deforming to the once-punctured disk defining the cohomological unit $e_K$;
- **Module-action and $S^1$-equivariant homotopies:** building the interpolating moduli spaces for the cap product $\iota_{[\mathcal{CO}](\alpha)}$ and the $S^1$-rotation homotopy comparing Connes' $B$ with $\Delta$ (Ganatra 2012 §5; Ganatra 2023).

## Sources

- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, Propositions 5.3–5.5, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
- S. Ganatra, *Cyclic homology, $S^1$-equivariant Floer cohomology and Calabi–Yau structures*, Geom. Topol. 27 (2023), 3461–3652, §5, [doi:10.2140/gt.2023.27.3461](https://doi.org/10.2140/gt.2023.27.3461).
- A. F. Ritter and I. Smith, *The monotone wrapped Fukaya category and the open-closed string map*, Selecta Math. (N.S.) 23 (2017), 533–642, §6, [doi:10.1007/s00029-016-0255-9](https://doi.org/10.1007/s00029-016-0255-9).
- N. Sheridan, *On the Fukaya category of a Fano hypersurface in projective space*, Publ. Math. Inst. Hautes Études Sci. 124 (2016), 165–317, Proposition 2.6, [doi:10.1007/s10240-016-0082-8](https://doi.org/10.1007/s10240-016-0082-8).
