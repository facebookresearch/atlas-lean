# Two dualizing complexes differ by an invertible derived object

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
and let $\omega_A^\bullet$ and $(\omega'_A)^\bullet$ be
[dualizing complexes](dualizing-complex.md) for $A$.
There exists an invertible object $L$ of the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(A)$ such that
$(\omega'_A)^\bullet$ is quasi-isomorphic to the
[derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md) $\omega_A^\bullet \otimes_A^{\mathbf L} L$.

## Expansion

- Define derived Hom over a ring (Stacks, Tag 0A5W).
- Define invertible objects of the derived category (Stacks, Tag 0B8H).
- Prove that $K \mapsto R\operatorname{Hom}_A(K, \omega_A^\bullet)$ is an anti-equivalence of $D_{Coh}(A)$ (Stacks, Tag 0A7C).
- Prove that an $A$-linear self-equivalence $F$ of $D^b_{Coh}(A)$ sends $A$ to an invertible object (Stacks, Tag 0A7E).
- Prove that an invertible object of $D(A)$ has finite Tor dimension (Stacks, proof of Tag 0A7F).
- Prove that for objects $K, L, M$ of $D(R)$ such that $L$ and $M$ have finite injective dimension, $R\operatorname{Hom}_R(L, M)$ has finite tor dimension, and $\tau_{\leq n}K$ is pseudo-coherent for every $n \in \mathbf Z$, the map $R\operatorname{Hom}_R(L, M) \otimes^{\mathbf L}_R K \to R\operatorname{Hom}_R(R\operatorname{Hom}_R(K, L), M)$ is an isomorphism (Stacks, Tag 0A69).

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.15 (Dualizing complexes), Lemma 47.15.5, <https://stacks.math.columbia.edu/tag/0A7F>.
- The Stacks Project, version a04446e (28 July 2026), Categories, definition of an invertible object, <https://stacks.math.columbia.edu/tag/0B8H>.
