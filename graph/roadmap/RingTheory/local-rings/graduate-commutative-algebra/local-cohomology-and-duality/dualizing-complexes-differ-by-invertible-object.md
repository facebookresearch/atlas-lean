# Two dualizing complexes differ by an invertible derived object

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
and let $\omega_A^\bullet$ and $(\omega'_A)^\bullet$ be
[dualizing complexes](dualizing-complex.md) for $A$.
There exists an invertible object $L$ of the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(A)$ such that
$(\omega'_A)^\bullet$ is quasi-isomorphic to
$\omega_A^\bullet \otimes_A^{\mathbf L} L$.

## Expansion

- Define derived Hom and the derived tensor product over a ring.
- Define invertible objects of the derived category (Stacks, Tag 0B8H).
- Prove that $K \mapsto R\operatorname{Hom}_A(K, \omega_A^\bullet)$ is an anti-equivalence of $D_{Coh}(A)$ (Stacks, Tag 0A7C).
- Prove that an $A$-linear self-equivalence $F$ of $D^b_{Coh}(A)$ sends $A$ to an invertible object (Stacks, Tag 0A7E).
- Prove that an invertible object of $D(A)$ has finite Tor dimension, as the proof of Stacks Tag 0A7F uses.
- Prove the evaluation isomorphism $R\operatorname{Hom}(L, M) \otimes^{\mathbf L} K \to R\operatorname{Hom}(R\operatorname{Hom}(K, L), M)$ under its hypotheses (Stacks, Tag 0A69).

## Depends on

- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- Duality on $D_{Coh}(A)$ (Stacks, Tag 0A7C).
- Equivalences of $D^b_{Coh}(A)$ come from invertible objects (Stacks, Tag 0A7E).
- The evaluation isomorphism for derived Hom (Stacks, Tag 0A69).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.15 (Dualizing complexes), Lemma 47.15.5, <https://stacks.math.columbia.edu/tag/0A7F>.
- The Stacks Project, version a04446e (28 July 2026), Categories, definition of an invertible object, <https://stacks.math.columbia.edu/tag/0B8H>.
