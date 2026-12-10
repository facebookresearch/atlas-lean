# Restricting a smooth action to the units

Let $k$ be a nontrivially normed field and $A$ a complete normed unital $k$-algebra. Let $M$ be a topological space charted on a topological space $H$, with a model with corners from $H$ into a normed $k$-vector space $E$. Fix $r\in\mathbb N\cup\{\infty,\omega\}$, where $\omega$ is the analytic order.

Suppose the multiplicative monoid of $A$ acts on $M$, and the action map $A\times M\to M$ is jointly $C^r$ in these charts, using the identity model on $A$. Then the restricted action map $A^\times\times M\to M$, $(u,x)\mapsto u\cdot x$, is jointly $C^r$ when the group of units $A^\times$ is charted by its inclusion in $A$.

Source: Mathlib, [regularity of the restricted action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/UnitsOfNormedAlgebra.lean#L86 "Units.contMDiffSMul").
