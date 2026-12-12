# Delone sets under bi-Lipschitz bijections

Let $f:X\to Y$ be a bijection between metric spaces $(X,d_X)$ and $(Y,d_Y)$. Suppose there are given constants $A,B>0$ such that, for all $u,v\in X$,

$$
d_X(u,v)\le A\,d_Y(f(u),f(v))
\qquad\text{and}\qquad
d_Y(f(u),f(v))\le B\,d_X(u,v).
$$

Given a [Delone set](packing-and-covering-radii.md) in $X$ with underlying set $D$, packing radius $p$ and covering radius $R$, its image is the Delone set in $Y$ with underlying set $f(D)$, packing radius $p/A$ and covering radius $BR$.

Source: Mathlib, [`Delone.DeloneSet.mapBilipschitz`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/AperiodicOrder/Delone/Basic.lean#L148 "Delone.DeloneSet.mapBilipschitz").
