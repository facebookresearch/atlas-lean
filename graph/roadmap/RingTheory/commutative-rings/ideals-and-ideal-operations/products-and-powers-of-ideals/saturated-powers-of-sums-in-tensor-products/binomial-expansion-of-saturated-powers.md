# Binomial expansion of saturated powers of an ideal sum in a tensor product

Let $k$ be a field. Take commutative Noetherian $k$-algebras $A$ and $B$, and assume that $R=A\otimes_k B$ is Noetherian as well. Choose two ideals $I,K$ in the first algebra and two ideals $J,L$ in the second. For an ideal $E$ of either factor, $ER$ denotes its extension to $R$ along the canonical map from that factor.

For ideals $U,V$ of a commutative ring $C$ and an integer $j\ge 0$, the [saturated power](saturated-power.md) $U^j:_C V^\infty$ is the union of the colons $U^j:_C V^t$ over positive integers $t$. Zeroth ordinary and saturated powers are the unit ideal of $C$.

**Theorem 3.7 (Hà–Jayanthan–Kumar–Nguyen) (not read; unverified).** For every integer $s\ge 0$, the following ideals of $R$ are equal:

$$
(IR+JR)^s :_R \big((KR)(LR)\big)^\infty
=\sum_{i=0}^{s}\big((I^i :_A K^\infty)R\big)\,\big((J^{s-i} :_B L^\infty)R\big).
$$

Thus each summand uses two saturations taken in the original factor rings; only then are the resulting ideals extended and multiplied in $R$. The saturating ideal on the left is $(KR)(LR)$, not $KR+LR$.

## Depends on

- The base is a [Field](../../../../../Algebra/rings-and-fields/field.md); the [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) hypothesis applies separately to $A$, $B$ and $R$.
- The underlying $k$-module of $R$ uses [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md); multiplication sends $(a\otimes b)(a'\otimes b')$ to $aa'\otimes bb'$.
- For an [Ideal of a ring](../../ideal.md), use [Extension and contraction of ideals along a ring homomorphism](../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) for the maps $a\mapsto a\otimes1$ and $b\mapsto1\otimes b$; only extension is used in the formula.
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md) gives the sums, products and their ordinary powers; the finite stages in each saturation are instances of [Colon of two ideals](../../operations-on-ideals/colon-ideal.md).
- [Saturated power of an ideal](saturated-power.md)

## Proof depends on

- [Containment of the binomial sum in the saturated power](saturated-binomial-containment.md) gives the inclusion from right to left.
- [The product of ideals distributes over the sum](../../operations-on-ideals/product-distributes-over-sum-of-ideals.md) for the ordinary binomial expansion.
- [How the colon changes under inclusion](../../colon-ideals-and-ideal-quotients/changing-the-two-arguments.md) for the ascending chain of finite stages.
- [A colon formula for two chains of ideals in a tensor product](ideal-chain-colon.md) for the reverse inclusion, with chains of ordinary powers and test ideals $K^t$ and $L^t$ at stage $t$.

## Related results

- [Eventual degree bounds for the index of reducibility](https://github.com/facebookresearch/atlas-lean/blob/9a16f98afdd55a97396f02e68cef761496900834/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/reducibility-indices-of-ordinary-powers/eventual-degree-bounds.md) concerns ordinary powers in one local ring and counts irreducible components, rather than computing an ideal after saturation.
- [The absorption index of an extended ideal](https://github.com/facebookresearch/atlas-lean/blob/08c628dc3d70ff9615f766bdfe041118ec68fa09/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/absorption-indices-in-content-algebras/absorption-index-of-an-extended-ideal.md) studies a numerical invariant of extension to a content algebra, distinct from the two extensions in this ideal identity.

## Expansion

The passage from finite stages to saturation requires stabilization of the colon chain in $R$ and the inclusion of each factor colon in its saturation. The ordinary powers calculation also needs the binomial formula for ideal sums and compatibility of powers with products and extension. The [chain formula](ideal-chain-colon.md) treats both test ideals at once, without a separate reduction to principal colons.

## Sources

- H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, [*Binomial expansion for saturated and symbolic powers of sums of ideals*](https://doi.org/10.1016/j.jalgebra.2022.12.037), *Journal of Algebra* **620** (2023), 690–710; Zbl 1522.13020 (not read; unverified).
- Locators for [arXiv:2112.09338v1](https://arxiv.org/abs/2112.09338v1): field and tensor-product setup on pp. 1–2 and in §3 on p. 7; Definition 1.1 on p. 2; Proposition 3.1 on p. 7; Lemma 3.6 on pp. 9–10; Theorem 3.7 and its proof on p. 10 (not read; unverified).
- Additional locators recorded for the principal-colon approach in the same version: Lemma 3.2, Lemma 3.3, Lemma 3.4, Lemma 3.5, Lemma 3.6(1) and Lemma 3.6(2) (not read; unverified). The two chain formulas used here are derived independently.
