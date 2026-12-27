# Omitting zero inputs from a finite supremum

Let $I$ be a finite index type, $K$ a type with a designated zero, and $M$ a conditionally complete lattice with a designated zero. Let $v:K\to M$ belong to a family of maps determined by their values, each sending zero to zero and having only nonnegative values. If the family $x:I\to K$ is not identically zero, then the supremum of $v(x(i))$ over all $i\in I$ equals its supremum over those $i$ with $x(i)\ne 0$.

## Sources

- Mathlib, [`Finite.iSup_eq_iSup_subtype`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Hom/Lattice.lean#L17 "Finite.iSup_eq_iSup_subtype").
