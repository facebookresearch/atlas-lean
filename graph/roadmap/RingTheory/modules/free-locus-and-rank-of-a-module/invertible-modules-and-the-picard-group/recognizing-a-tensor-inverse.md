# Recognizing invertibility from a tensor partner

Let $R$ be a commutative semiring with identity. Suppose $M,N$ are $R$-semimodules and a linear isomorphism $M\otimes_R N\simeq R$ is given. Then $N$ is invertible: the canonical evaluation $N^\vee\otimes_R N\to R$ is bijective. No identification of $M$ with a dual and no finite generation hypothesis are assumed as input.

## Sources

- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 15.119.2, Tag 0B8I](https://stacks.math.columbia.edu/tag/0B8I), implication (3) ⇒ (2) and the evaluation description following the proof, for commutative rings; the declaration applies to semimodules.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible.right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L149 "Module.Invertible.right").
