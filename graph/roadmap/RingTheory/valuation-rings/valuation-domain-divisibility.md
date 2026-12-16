# Valuation domain: divisibility is total

Let $V$ be a commutative integral domain. It is a **valuation domain** if for all $a,b\in V$, either $b=ac$ for some $c\in V$, or $a=bc$ for some $c\in V$. This compares elements by divisibility, not by an ordering of their values as elements of a field. The definition includes fields.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [ValuationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L58-L63 "ValuationRing"): the class assumes a commutative ring and `IsDomain` and carries the comparability condition of `PreValuationRing`.
