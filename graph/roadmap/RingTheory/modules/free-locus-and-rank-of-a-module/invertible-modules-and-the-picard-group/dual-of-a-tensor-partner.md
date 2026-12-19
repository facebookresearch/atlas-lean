# A tensor pairing with the base identifies a partner with the dual

Let $R$ be a commutative semiring with identity. Given $R$-semimodules $M,N$ and a linear isomorphism $e:M\otimes_R N\to R$, there is an $R$-linear isomorphism

$$
M\longrightarrow N^\vee,\qquad m\longmapsto\bigl(n\longmapsto e(m\otimes n)\bigr).
$$

The map to the dual uses the specified pairing $e$, not an unrelated choice of isomorphism.

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.119.2, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I), the identification of the tensor partner with the dual (interchanging the two factors), over a commutative ring. The pinned equivalence over a semiring gives the map induced by the specified pairing.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible.linearEquivDual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L145 "Module.Invertible.linearEquivDual").
