# Factoring a map measurable for a pullback sigma-algebra

Let $Y$ be a measurable space, $f:X\to Y$ a function, and $Z$ a nonempty standard Borel space. Equip $X$ with the pullback sigma-algebra, whose measurable sets are the inverse images of measurable subsets of $Y$. If $g:X\to Z$ is measurable for this structure, there is a measurable $h:Y\to Z$ such that $g=h\circ f$ everywhere. This also holds for empty $X$: a constant map to a chosen point of $Z$ suffices. The nonemptiness hypothesis on $Z$ avoids having to construct a map from nonempty $Y$ to the empty set.

Source: Mathlib, [`Measurable.exists_eq_measurable_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/FactorsThrough.lean#L80 "Measurable.exists_eq_measurable_comp").
