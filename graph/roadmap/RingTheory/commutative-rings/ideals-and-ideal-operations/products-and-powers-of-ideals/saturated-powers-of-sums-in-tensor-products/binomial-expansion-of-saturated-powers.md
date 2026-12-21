# Binomial expansion of saturated powers of an ideal sum in a tensor product

Let $k$ be a field. Take commutative Noetherian $k$-algebras $A$ and $B$, and assume that $R=A\otimes_k B$ is Noetherian as well. Choose two ideals $I,K$ in the first algebra and two ideals $J,L$ in the second. For an ideal $E$ of either factor, $ER$ denotes its extension to $R$ along the canonical map from that factor.

For ideals $U,V$ of a ring $C$, write $U^j$ for the ordinary ideal power, with $U^0=C$. The saturation used in Definition 1.1 is

$$
U^j :_C V^\infty=\bigcup_{t\ge1}(U^j :_C V^t),\qquad U^j :_C V^t=\{c\in C:cV^t\subseteq U^j\}.
$$

The symbol $V^\infty$ in the colon denotes this union, not an ideal power by which one divides. At $j=0$ the saturation is the unit ideal of $C$.

**Theorem 3.7 (Hà–Jayanthan–Kumar–Nguyen).** For $s\in\mathbb N$, using the zeroth-power convention above, the following ideals of $R$ are equal:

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


- Proposition 3.1 puts each product on the right into the left side: multiplying by a high enough power of $(KR)(LR)$ places its two factors together in $(IR)^i(JR)^{s-i}\subseteq (IR+JR)^s$.
- For the reverse inclusion, Noetherianity gives a finite stage $t$ for the saturation in $R$, and Lemma 3.6(2) applies first to $K^t$ and then to $L^t$ in the ordinary expansion of $(IR+JR)^s$, obtained using [The product of ideals distributes over the sum](../../operations-on-ideals/product-distributes-over-sum-of-ideals.md), putting each term inside the corresponding product of saturated powers.
- [Containment of the binomial sum in the saturated power](saturated-binomial-containment.md)

## Related results

- [Eventual degree bounds for the index of reducibility](https://github.com/facebookresearch/atlas-lean/blob/9a16f98afdd55a97396f02e68cef761496900834/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/reducibility-indices-of-ordinary-powers/eventual-degree-bounds.md) concerns ordinary powers in one local ring and counts irreducible components, rather than computing an ideal after saturation.
- [The absorption index of an extended ideal](https://github.com/facebookresearch/atlas-lean/blob/08c628dc3d70ff9615f766bdfe041118ec68fa09/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/absorption-indices-in-content-algebras/absorption-index-of-an-extended-ideal.md) studies a numerical invariant of extension to a content algebra, distinct from the two extensions in this ideal identity.

## Expansion

- For the reverse containment, justify the choice of a single stage $t\ge1$ by stabilization of the ascending colon chain in the Noetherian ring $R$. Use the existing distributivity link for the ordinary binomial expansion of $(IR+JR)^s$. Justify replacing the colon by $\big((KR)(LR)\big)^t$ with successive colons by $(KR)^t$ and $(LR)^t$, using the power-of-a-product and iterated-colon identities.
- Establish Lemma 3.6(2) by iterating the principal-colon tail inclusion of Lemma 3.6(1) and proving the reverse containment for a principal ideal. For an arbitrary ideal, use a finite generating set to write its colon as an intersection of principal colons, and expand that intersection using Lemma 3.5. The latter uses the intersection identity for sums with a common ideal in Lemma 3.3 and the truncated-sum intersection identity in Lemma 3.4. Apply Lemma 3.6(2) first to $K^t$ and then, with the factors exchanged, to $L^t$. Each resulting finite-stage colon lies in its corresponding factor saturation.
- Account for the tensor-product identities used in these proofs: the product of ideals extended from opposite factors equals their intersection (Lemma 3.2, used in Lemmas 3.3, 3.4 and 3.6(1)); extension from one factor commutes with the principal colon used in Lemma 3.6(1).

## Sources

- H. T. Hà, A. V. Jayanthan, A. Kumar and H. D. Nguyen, [*Binomial expansion for saturated and symbolic powers of sums of ideals*](https://doi.org/10.1016/j.jalgebra.2022.12.037), *Journal of Algebra* **620** (2023), 690–710; Zbl 1522.13020. Locators for [arXiv:2112.09338v1](https://arxiv.org/abs/2112.09338v1): field and tensor-product setup on pp. 1–2 and in §3 on p. 7; Definition 1.1 on p. 2; Proposition 3.1 on p. 7; Lemma 3.6 on pp. 9–10; Theorem 3.7 and its proof on p. 10.
