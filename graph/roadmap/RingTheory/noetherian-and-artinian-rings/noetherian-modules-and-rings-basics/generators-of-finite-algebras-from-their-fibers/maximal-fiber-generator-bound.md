# A generator bound from the maximal fibers of a finite algebra

Let $R$ be a commutative Noetherian ring with identity. Give its maximal spectrum $X=\operatorname{Max}R$ the subspace topology from the Zariski topology on $\operatorname{Spec}R$. Suppose $d=\dim X$ is finite: $d$ measures the maximum length of a strict chain of nonempty irreducible closed subsets of $X$.

Let $A$ be a finitely generated $R$-module equipped with an $R$-bilinear multiplication $A\times A\to A$. No associativity, commutativity or multiplicative identity is required of this multiplication. At a maximal ideal $\mathfrak m$, write $k(\mathfrak m)=R/\mathfrak m$ and give the fiber

$$
A(\mathfrak m)=A\otimes_R k(\mathfrak m)
$$

the multiplication induced from $A$. A tuple generates as a **nonunital algebra** if the smallest submodule over the coefficient ring that contains the tuple and is closed under multiplication is the whole algebra; there is no requirement to include an identity in that submodule.

**Theorem.** Fix a nonnegative integer $n$. If, for each maximal ideal $\mathfrak m$ of $R$, some $n$ elements generate $A(\mathfrak m)$ as a nonunital $k(\mathfrak m)$-algebra, then at most $n+d$ elements of $A$ generate it as a nonunital $R$-algebra.

## Depends on

- [Noetherian ring](../../noetherian-ring.md) specifies the base ring, and [Finitely generated module](../../../modules/finitely-generated-module.md) gives the finiteness condition on the underlying module of $A$.
- [Submodule](../../../../Algebra/modules/submodule.md) provides the additive and scalar closure used in generation; the product is a [Linear map](../../../../Algebra/modules/linear-map.md) in either argument with the other fixed.
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md) supplies $k(\mathfrak m)$, and [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md) describes the underlying module of the fiber.
- Give $X=\operatorname{Max}R$ the [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) inherited from $\operatorname{Spec}R$; [Krull dimension drops on proper closed subsets of irreducible sets](../../../../Topology/general-topology/topological-krull-dim-add-one-le-of-is-c.md) uses the chain-length convention for the dimension of this space.

## Proof depends on


- Lemma 2.1 tests whether a fixed global tuple generates by checking all of its maximal fibers and using [Nakayama's lemma for maps onto a finite module](../../../local-rings/nakayama-surjectivity-criterion.md) after localization.
- Lemma 2.2 shows that generation persists on an open neighborhood of a prime by choosing finitely many parenthesized products of the tuple whose values span its fiber.
- Lemma 2.3 gives the same openness for a partial tuple that can be extended to a generating $n$-tuple in the fiber.
- In §3 the [Chinese remainder theorem as an algebra isomorphism](../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md) lets one prescribe the next element in finitely many maximal fibers at once, and the dimension drop on the remaining strata gives the bound.
- [Maximal fibers detect generation by a fixed tuple](generation-detected-in-maximal-fibers.md)
- [The generating locus of a fixed tuple is open](fixed-tuple-generation-is-open.md)
- [Extendibility to a generating tuple is open](fiber-tuple-extendibility-is-open.md)
- [Dimension bounds for strata of extendible fiber tuples](extendible-tuples-on-maximal-strata.md)

## Sources

- Uriya A. First and Zinovy Reichstein, [*On the number of generators of an algebra*](https://doi.org/10.1016/j.crma.2016.11.015), *C. R. Math. Acad. Sci. Paris* **355** (2017), no. 1, 5–9. Locators for [arXiv:1610.08156v3](https://arxiv.org/abs/1610.08156v3): the conventions, Theorem 1.2 and the footnote on dimension, p. 1; generation by closure and Lemmas 2.1–2.3, pp. 2–3; proof in §3, p. 3.
