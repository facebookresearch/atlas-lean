# Isometries preserve distance to a set

Let $(X,d_X)$ and $(Y,d_Y)$ be pseudometric spaces and $T : X \to Y$ a map satisfying $d_Y(Tu,Tv) = d_X(u,v)$ for all $u,v \in X$. In either space write $d(x,S) = \inf_{s \in S} d(x,s)$ for nonempty $S$, with $d(x,\varnothing) = 0$. For every $S \subseteq X$ and $x \in X$,

$$
d_Y(Tx,T(S)) = d_X(x,S).
$$

Source: Mathlib, [`Metric.infDist_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L600).
