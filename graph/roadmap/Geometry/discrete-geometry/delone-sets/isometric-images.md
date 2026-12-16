# Delone sets under isometric bijections

Let $f:X\to Y$ be a distance-preserving bijection between metric spaces. It induces a bijection from the [Delone sets](packing-and-covering-radii.md) in $X$ to those in $Y$. The forward map takes the underlying set $D\subseteq X$ to $f(D)$, keeping its chosen packing and covering radii. In the reverse direction, a Delone set with underlying set $E\subseteq Y$ goes to one with underlying set $f^{-1}(E)$ and the same two radii.

Source: Mathlib, [`Delone.DeloneSet.mapIsometry`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/AperiodicOrder/Delone/Basic.lean#L186 "Delone.DeloneSet.mapIsometry").
