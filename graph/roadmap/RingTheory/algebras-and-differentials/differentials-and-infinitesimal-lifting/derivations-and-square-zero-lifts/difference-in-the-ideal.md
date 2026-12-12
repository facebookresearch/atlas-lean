# The difference of two algebra maps with the same reduction

Let $R$ and $A$ be commutative semirings with identity, with $A$ an $R$-algebra, and let $B$ be a commutative ring with an $R$-algebra structure. Fix an ideal $I$ of $B$ and write $q:B\to B/I$ for the projection. Given $R$-algebra maps $f,g:A\to B$ with $q\circ f=q\circ g$, their difference defines an $R$-linear map

$$ A\longrightarrow I,\qquad a\longmapsto f(a)-g(a). $$

This is a difference in the ring $B$, with values regarded as elements of its ideal $I$. There is no assumption $I^2=0$ in this construction.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 17.28.11 (Tag 01UP), statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/modules.tex#L5007-L5051), the subtraction of two sections in the proof, in the more restrictive square-zero setting. The pinned linear difference only requires agreement modulo the ideal.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [diffToIdealOfQuotientCompEq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/ToSquareZero.lean#L32 "diffToIdealOfQuotientCompEq").
