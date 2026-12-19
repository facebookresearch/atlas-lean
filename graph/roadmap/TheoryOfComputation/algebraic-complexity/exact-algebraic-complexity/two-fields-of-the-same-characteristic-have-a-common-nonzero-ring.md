# Two fields of the same characteristic have homomorphisms to a common nonzero ring

Let $p$ be a natural number and let $F$ and $K$ be fields of characteristic $p$.

**Lemma.** There are a nonzero commutative ring $T$ and ring homomorphisms $F\to T$ and $K\to T$.

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [Every field has a smallest subfield, a copy of the rationals or of a prime field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/smallest-subfield-of-a-field.md)
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [A product basis for the tensor product of free modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)

## Sources

- Anthropic, [`exists_common_ring`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Rate/Transfer.lean#L25-L40): "Two fields of the same characteristic have homomorphisms to a common nonzero ring, namely their tensor product over the prime field." The Lean proof takes the tensor product over `ZMod p` for $p$ prime and over $\mathbb Q$ for $p=0$.
- Why the statement is settled: it is used in the proof of `lem_transfer` ([Transfer.lean L24](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L24)), which is used by `thm_allfields` at [Fields.lean L104 and L108](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L102-L110), which is used by `Solution.mainTheorem`, whose Lean proof the repository's [comparator.json](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/comparator.json) checks (see the page on the same-characteristic transfer). The repository's `paper.pdf` does not settle it.
