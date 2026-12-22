# Schemes with shrinking nested pieces are defined everywhere

Let $\alpha$ be a complete pseudometric space and $A$ a family of nonempty subsets of $\alpha$ indexed by finite lists in $\beta$, such that for every list $l$ and entry $a$ the closure of $A(a::l)$, the set indexed by $l$ with $a$ put in front, is contained in $A(l)$, and such that, writing $r_n(x)=[x_{n-1},\ldots,x_0]$ for the first $n$ entries of a sequence $x$ in reverse order (the empty list for $n=0$), the diameter of $A(r_n(x))$ tends to $0$ as $n\to\infty$ for every infinite sequence $x$. Then the map induced by $A$ is defined on all infinite sequences.

## Sources

Source: Mathlib, [`CantorScheme.ClosureAntitone.map_of_vanishingDiam`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CantorScheme.lean#L157 "CantorScheme.ClosureAntitone.map_of_vanishingDiam").
