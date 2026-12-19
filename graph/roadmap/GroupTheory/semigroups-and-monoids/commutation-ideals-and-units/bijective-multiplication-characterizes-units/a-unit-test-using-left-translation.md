# A unit test using left translation

Let $M$ be a monoid with identity $1$, and let $a\in M$. Then $a$ is a unit (there is a $b\in M$ with $ab=ba=1$) if and only if left multiplication $x\mapsto ax$ is a bijection from $M$ to itself.

Source: [Mathlib, `IsUnit.isUnit_iff_mulLeft_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Basic.lean#L279 "IsUnit.isUnit_iff_mulLeft_bijective").
