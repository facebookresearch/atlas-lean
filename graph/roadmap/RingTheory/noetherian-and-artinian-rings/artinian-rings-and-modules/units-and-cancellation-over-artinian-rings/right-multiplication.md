# Right cancellation detects units in a left Artinian semiring

Let $S$ be a unital semiring satisfying the descending chain condition on left ideals, and let $a\in S$. Then $a$ has a two-sided multiplicative inverse if and only if right multiplication $x\mapsto xa$ on $S$ is injective. In other words, the test is

$$\forall x,y\in S,\qquad xa=ya\ \Longrightarrow\ x=y.$$

This is cancellation of $a$ on the right, under a chain condition on the left. The criterion compares arbitrary products, not just products that are zero; no subtraction operation is assumed.

## Related results

- [An injective endomorphism of an Artinian semimodule is surjective](https://github.com/facebookresearch/atlas-lean/blob/66137336cc93737c816dab6ec058bc136e4eaca3/graph/roadmap/RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/stable-images-of-artinian-endomorphisms/injective-implies-surjective.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.isUnit_iff_isRightRegular](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L443 "IsArtinianRing.isUnit_iff_isRightRegular").
