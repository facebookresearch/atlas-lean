# Charts on the quotient by a free properly discontinuous action

Let $M$ be a Hausdorff, locally compact topological space that is a charted space modelled on a topological space $H$. Let a group $G$ act on $M$ with the following properties.

- Each map $x\mapsto g\cdot x$ is continuous.
- The action is properly discontinuous: for all compact sets $K,L\subseteq M$, only finitely many $g\in G$ satisfy $(g\cdot K)\cap L\neq\emptyset$.
- The action is cancellative: $g\cdot x=g\cdot y$ implies $x=y$, and $g\cdot x=h\cdot x$ implies $g=h$. In particular the action is free.

Then the orbit space $M/G$, with the quotient topology, is given a charted-space structure modelled on $H$, as follows. For each orbit $q$, choose a point $\tilde q\in M$ in it. The chart at $q$ is the local inverse of the quotient map at $\tilde q$, followed by the chart of $M$ at $\tilde q$. The atlas consists of these charts.

## Sources

- Mathlib, [`MulAction.instChartedSpaceQuotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Quotient.lean#L50 "MulAction.instChartedSpaceQuotient").
