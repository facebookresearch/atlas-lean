# Limits preserve non-strict inequalities

Let $\alpha$ be a topological space with a preorder $\le$ whose graph $\{(a, b) \in \alpha \times \alpha : a \le b\}$ is
closed in $\alpha \times \alpha$ (for example $\mathbb{R}$ with its usual order and topology). Let $F$ be a filter on a
set $\beta$ other than the trivial filter that contains the empty set, and let $f, g : \beta \to \alpha$ satisfy
$f(x) \le g(x)$ for every $x \in \beta$. If $f$ tends to $a_1$ and $g$ tends to $a_2$ along $F$, then $a_1 \le a_2$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, file
  Mathlib/Topology/Order/OrderClosed.lean, lines 477–479.
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L477-L479>
