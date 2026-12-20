# An extended chart target agrees locally with the model range

Let $M$ be a topological space charted on a topological space $H$, and let $I:H\to E$ be a model with corners in a normed vector space $E$ over a nontrivially normed field $k$. For $x\in M$, let $e:U\to V$ be its chosen chart, with $x\in U$. Write $c=I\circ e$ for its extended chart and $T=I(V)$ for the target of $c$.

There is an open neighbourhood $O$ of $c(x)$ in $E$ such that

$$
O\cap T=O\cap I(H).
$$

Source: Mathlib, [`extChartAt_target_eventuallyEqSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L603 "extChartAt_target_eventuallyEqSet").
