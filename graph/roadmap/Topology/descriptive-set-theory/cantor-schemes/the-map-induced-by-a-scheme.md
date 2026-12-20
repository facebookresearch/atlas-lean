# The map induced by a scheme

Let $A$ assign a subset $A(l)$ of a type $\alpha$ to every finite list $l$ of elements of $\beta$. For an infinite sequence $x=(x_0,x_1,\ldots)$ in $\beta$ and $n\ge 0$, let $r_n(x)$ be the list of its first $n$ entries, newest first: $r_n(x)=[x_{n-1},\ldots,x_1,x_0]$, the empty list for $n=0$. The map induced by $A$ is defined on the sequences $x$ for which the sets $A(r_n(x))$, $n\ge 0$, have a common point, and sends such an $x$ to a chosen common point.

## Sources

Source: Mathlib, [`CantorScheme.inducedMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CantorScheme.lean#L56 "CantorScheme.inducedMap").
