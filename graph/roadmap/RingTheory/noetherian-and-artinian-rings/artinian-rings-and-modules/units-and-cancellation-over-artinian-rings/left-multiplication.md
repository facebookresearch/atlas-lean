# Left cancellation detects units in a right Artinian semiring

Let $S$ be a unital semiring satisfying the descending chain condition on right ideals. Equivalently its opposite semiring, with multiplication in reverse order, is left Artinian. For each $a\in S$, having a two-sided multiplicative inverse is equivalent to injectivity of **left** multiplication $x\mapsto ax$ on $S$:

$$\forall x,y\in S,\qquad ax=ay\ \Longrightarrow\ x=y.$$

The hypothesis is on the opposite semiring; it does not require $S$ to be Artinian on both sides.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.isUnit_iff_isLeftRegular](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L450 "IsArtinianRing.isUnit_iff_isLeftRegular").
