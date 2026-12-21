# Limit superior along a filter

For a function $u:I\to L$ into a conditionally complete lattice and a filter $F$ on $I$, the limit superior of $u$ along $F$ is the lattice infimum of all $a\in L$ such that $u(i)\le a$ eventually along $F$. If the set of eventual upper bounds is empty or not bounded below, the definition still uses the given infimum operation, but conditional completeness alone does not specify its value.

## Idea

For an ordinary real sequence, throwing away finitely many early terms does not change which upper bounds hold eventually. Taking the infimum keeps the sharpest bound in this limiting sense.

## Statements

- [The infimum of eventual upper bounds (`Filter.limsup`)](the-infimum-of-eventual-upper-bounds.md)

## In Mathlib

- [An upper bound for the limit superior of a sum in a densely ordered, conditionally complete, linearly ordered additive commutative group under filter bounds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/LiminfLimsup.lean#L56 "limsup_add_le")
- [An eventually bounded function into a conditionally complete linear order converges if its limit inferior and limit superior agree in the order topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/LiminfLimsup.lean#L298 "tendsto_of_liminf_eq_limsup")
