# Central endomorphisms of finitely generated faithful reflexive modules over commutative Noetherian rings

Work over a commutative Noetherian ring $R$. Suppose a finite set generates the $R$-module $M$. Assume that $M$ is faithful: if $rM=0$ for $r\in R$, then $r=0$. Write $M^*=\operatorname{Hom}_R(M,R)$. Assume also that $M$ is reflexive, meaning that the evaluation map $M\to (M^*)^*$ sending $m$ to $(\alpha\mapsto\alpha(m))$ is an isomorphism.

The *trace ideal* $I=\tau_M(R)$ is the sum in $R$ of the images $\alpha(M)$ over all $\alpha\in M^*$. Equivalently, it is the image of the evaluation pairing $M\otimes_R M^*\to R$, $m\otimes\alpha\mapsto\alpha(m)$. Here trace refers to an ideal attached to the module, not to a scalar attached to a matrix.

**Theorem (Lindo, Theorem 3.9).** There is a canonical isomorphism of $R$-algebras

$$
\sigma:\operatorname{End}_R(I)\longrightarrow Z\bigl(\operatorname{End}_R(M)\bigr).
$$

On the left, $I$ is an $R$-module and multiplication of its linear endomorphisms is composition. The target consists of the endomorphisms of $M$ that commute with every $R$-linear self-map of $M$. For $u\in\operatorname{End}_R(I)$ the map $\sigma(u)$ is characterized by

$$
\alpha\bigl(\sigma(u)(m)\bigr)=u\bigl(\alpha(m)\bigr)\qquad (m\in M,\ \alpha\in M^*).
$$

## Depends on

- [Trace ideal of a module](trace-ideal-of-a-module.md), for the ideal $I=\tau_M(R)$
- [The submonoid of central elements](../../../../GroupTheory/semigroups-and-monoids/commutation-ideals-and-units/centres-of-unital-multiplicative-structures/the-submonoid-of-central-elements.md)
- The base is a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) and $M$ is a [Finitely generated module](../../finitely-generated-module.md); faithfulness of $M$ is the [Faithful action](../../../../GroupTheory/permutation-groups/group-actions/faithful-action.md) condition for the scalar action of $R$ on $M$.
- Use [Linear map](../../../../Algebra/modules/linear-map.md) for functionals, endomorphisms and the dual $M^*$.
- The module version of [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md) gives each image $\alpha(M)$ as a submodule of $R$, hence an [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md); summing these images means taking finite sums of their elements.
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) gives $M\otimes_R M^*$ and the evaluation pairing in the equivalent description of the trace ideal.

## Proof depends on

- Diagram (3.0.2) precomposes $I\xrightarrow{u} I\hookrightarrow R$ with the trace pairing onto $I$ and uses reflexivity and [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) to turn the resulting functional on $M\otimes_R M^*$ into an endomorphism of $M$ (v2, pp. 6–7).
- Lemma 3.1 identifies the image by the displayed evaluation identity: for each endomorphism in the image the same unique $u$ works for all functionals (p. 7).
- Proposition 3.2 makes $\sigma$ an injective $R$-algebra map into the center, using that the functionals separate points of a reflexive module to check commutation with every endomorphism (pp. 7–8).
- Corollary 3.8 gives a map back for faithful torsionless modules, applicable because reflexivity implies injective evaluation; for a central $f$ it sends each $\alpha(m)$ to $\alpha(f(m))$, and the evaluation identity gives $\sigma(f')=f$ for this induced endomorphism $f'$ of $I$ (pp. 10–11).

## Related results

- [Trace ideal of a tensor product with a projective factor](https://github.com/facebookresearch/atlas-lean/blob/6cab2e27c7551d26ee7cff9ed355d0b7cde639a5/graph/roadmap/RingTheory/commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/trace-ideal-of-a-tensor-product-with-a-projective-factor.md) uses the same module-trace construction in a tensor-product formula; Lindo’s theorem concerns the center of an endomorphism ring instead.

## Expansion

A good expansion links these prerequisites:

- Reflexive modules: the evaluation map into the double dual is bijective (Lindo, Definition 2.1, pp. 2–3; Mathlib has `Module.IsReflexive`; no page yet).
- The trace pairing $M\otimes_RM^*\to R$, whose image is the [trace ideal](trace-ideal-of-a-module.md) (Lindo, (2.0.1), pp. 2–3) (the pairing has no page yet).
- The injective $R$-algebra map $\sigma$ into the center (Lindo, (3.0.2), Lemma 3.1 and Proposition 3.2, pp. 6–8) (no page yet).
- The inverse map for faithful torsionless modules (Lindo, Corollary 3.8, pp. 10–11) (no page yet).

## Sources

- H. Lindo, *Trace ideals and centers of endomorphism rings of modules over commutative rings*, *J. Algebra* **482** (2017), 102–130. DOI `10.1016/j.jalgebra.2016.10.026`; Zbl 1367.16026. Locators for [arXiv:1603.08576v2](https://arxiv.org/abs/1603.08576v2): the trace pairing (2.0.1), evaluation and Definition 2.1, pp. 2–3; (3.0.2), Lemma 3.1 and Proposition 3.2, pp. 6–8; Corollary 3.8 and Theorem 3.9 with proof, pp. 10–11.
