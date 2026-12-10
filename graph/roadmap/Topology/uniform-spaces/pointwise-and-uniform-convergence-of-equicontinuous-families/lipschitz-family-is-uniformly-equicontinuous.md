# A family of functions with a common Lipschitz constant is uniformly equicontinuous

Let $\gamma$ and $\beta$ be pseudo-extended-metric spaces (distances in $[0, \infty]$, possibly zero between distinct points), $A$ an index set, $K \ge 0$ a real number and $f : A \to (\gamma \to \beta)$ a family of functions each of which is $K$-Lipschitz: $d(f_c(x), f_c(y)) \le K\, d(x, y)$ for all $c \in A$ and $x, y \in \gamma$. Then the family is uniformly equicontinuous: for every entourage $U$ of $\beta$ there is an entourage $V$ of $\gamma$ such that $(f_c(x), f_c(y)) \in U$ for all $(x, y) \in V$ and all $c \in A$. In particular it is equicontinuous.

For metric spaces this says that for every $\varepsilon > 0$ one $\delta > 0$ works for all members: if $K > 0$ take $\delta = \varepsilon / K$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the statement: `LipschitzWith.uniformEquicontinuous`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/UniformConvergence.lean#L92-L95.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for uniform equicontinuity of a family: `UniformEquicontinuous`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Equicontinuity.lean#L138-L141.
