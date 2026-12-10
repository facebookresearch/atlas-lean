# The fixed points of a monotone map form a complete lattice

Let $\alpha$ be a complete lattice and $f : \alpha \to \alpha$ a monotone map. Then the set $\{a \in \alpha : f(a) = a\}$ of fixed points of $f$, ordered as a subset of $\alpha$, is a complete lattice: every set of fixed points has a least upper bound and a greatest lower bound among the fixed points. These bounds need not be the supremum and infimum taken in $\alpha$; the least upper bound of a set $s$ of fixed points is the least fixed point of $f$ above $\sup s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`fixedPoints.completeLattice`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L253 "fixedPoints.completeLattice").
