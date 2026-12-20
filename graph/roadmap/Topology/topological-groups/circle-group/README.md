# Circle group

The circle group consists of the complex numbers $z$ with $|z|=1$. Its operation is complex multiplication, its identity is $1$, and it carries the subspace topology from $\mathbb C$.

## Idea

Multiplying by a point of the circle rotates the circle. Writing a point as $e^{it}$ turns that multiplication into addition of angles modulo $2\pi$.

## Statements

- [Complex numbers of absolute value one (`Circle`)](complex-numbers-of-absolute-value-one.md)

## In Mathlib

- [The principal argument identifies circle points with angles in the half-open interval from minus pi to pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L63 "Circle.argEquiv")
- [The additive circle is the quotient by the integer multiples of a period](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/AddCircle/Defs.lean#L189 "AddCircle")
- [The additive circle of period one is the real line modulo the integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/AddCircle/Real.lean#L51 "UnitAddCircle")
