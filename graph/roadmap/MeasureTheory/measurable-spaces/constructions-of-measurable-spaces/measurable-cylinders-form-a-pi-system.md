# Measurable cylinders form a π-system

Let $(X_i,\mathcal A_i)_{i\in I}$ be measurable spaces indexed by an arbitrary set $I$. A measurable cylinder in $X=\prod_{i\in I}X_i$ is a set

$$\{x\in X:(x_i)_{i\in J}\in B\},$$

where $J\subseteq I$ is finite, possibly empty, and $B$ belongs to the product σ-algebra on $\prod_{i\in J} X_i$. These cylinders form a π-system: whenever two of them have nonempty intersection, that intersection is a measurable cylinder.

## Sources

- Mathlib, [the cylinder and its measurable base](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Cylinders.lean#L269-L275), [`MeasureTheory.isPiSystem_measurableCylinders`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Cylinders.lean#L334-L335) and [`IsPiSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/PiSystem.lean#L73-L74).
