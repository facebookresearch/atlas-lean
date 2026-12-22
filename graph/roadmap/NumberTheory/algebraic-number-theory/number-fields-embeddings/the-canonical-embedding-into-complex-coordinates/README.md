# The canonical embedding into complex coordinates

For a field $K$, form the product of copies of $\mathbb C$ indexed by all field embeddings $\varphi:K\to\mathbb C$. The canonical map is the ring homomorphism that sends each $x\in K$ to the tuple with coordinate $\varphi(x)$ at $\varphi$. No finiteness assumption is needed to define the map.

## Idea

For a number field this places all conjugate values side by side; unlike the mixed embedding it keeps both members of each non-real pair.

## Statements

- [Simultaneous evaluation at all embeddings](simultaneous-evaluation-at-all-embeddings.md) — `NumberField.canonicalEmbedding`.

## In Mathlib

- [Reindexing the embeddings of a number field by the indices of its integral basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/EquivReindex.lean#L33 "NumberField.equivReindex")
- [The mixed embedding uses real coordinates and one complex coordinate per conjugate pair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean#L192 "NumberField.mixedEmbedding")
