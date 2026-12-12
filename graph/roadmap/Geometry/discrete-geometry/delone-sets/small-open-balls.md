# A small open ball contains at most one Delone point

Let $D$ be a [Delone set](packing-and-covering-radii.md) with packing radius $p$ in a metric space $(X,d)$. Choose any centre $z\in X$ and any radius $0\le r\le p/2$. If $x,y\in D$ both lie in the open ball about $z$, meaning $d(x,z)<r$ and $d(y,z)<r$, then $x=y$.

Source: Mathlib, [`Delone.DeloneSet.eq_of_mem_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/AperiodicOrder/Delone/Basic.lean#L131 "Delone.DeloneSet.eq_of_mem_ball").
