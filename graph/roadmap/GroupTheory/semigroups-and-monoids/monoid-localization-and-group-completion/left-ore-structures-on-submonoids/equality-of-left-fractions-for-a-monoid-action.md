# Equality of left fractions for a monoid action

Let $R$ be a monoid, $S$ a submonoid equipped with left Ore data, and $X$ a set with a left action of $R$. For $x,y\in X$ and $s,t\in S$, write $s^{-1}x$ and $t^{-1}y$ for their formal left fractions. The Ore localization of $X$ at $S$ is the quotient of $X\times S$ by the relation below, and a formal fraction is the class of its numerator–denominator pair. The two classes are equal if and only if there are $u\in S$ and $v\in R$ such that $u\cdot y=v\cdot x$ and $ut=vs$.

Sources:

- [Mathlib, `OreLocalization.oreDiv_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Basic.lean#L129 "OreLocalization.oreDiv_eq_iff").
- [Mathlib, `OreLocalization.oreEqv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Basic.lean#L63 "OreLocalization.oreEqv").
- [Mathlib, `OreLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OreLocalization/Basic.lean#L90 "OreLocalization").
