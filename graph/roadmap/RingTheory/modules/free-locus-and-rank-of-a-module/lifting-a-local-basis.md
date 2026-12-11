# Recognizing a basis of a finite flat module over a local ring

Let $R$ be a commutative local ring with residue field $k$, and $M$ a finitely generated flat $R$-module. Take a family $v_i\in M$ indexed by a set $I$. Suppose the linear map

$$k^{(I)}\longrightarrow k\otimes_R M,\qquad(c_i)\longmapsto\sum_i c_i(1\otimes v_i)$$

is bijective. Then $R^{(I)}\to M$, $(a_i)\mapsto\sum_i a_i v_i$, is bijective as well. The notation $R^{(I)}$ and $k^{(I)}$ means finitely supported coefficient families. Thus the *given lifts*, not just some family of the same size, form an $R$-basis.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00NZ](https://stacks.math.columbia.edu/tag/00NZ), proof of Lemma 10.78.5: lifts of a residue basis generate by Nakayama and are independent by flatness. The pinned version formulates this for the given family via its linear-combination map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.IsLocalRing.linearCombination_bijective_of_flat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Module.lean#L289 "Module.IsLocalRing.linearCombination_bijective_of_flat").
