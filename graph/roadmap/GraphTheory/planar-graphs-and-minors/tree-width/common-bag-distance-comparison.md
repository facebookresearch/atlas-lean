# From common-bag estimates to a bound for all pairs

Let $G$ be a finite connected simple graph on $V$ with positive real edge lengths.
Write $d(x,y)$ for the infimum of the sums of edge lengths along simple paths
from $x$ to $y$, including the empty path of length zero from $x$ to itself.
Let $(B_i)_{i\in I}$ be any family of nonempty finite subsets of $V$, with
$d(x,B_i)=\min_{z\in B_i}d(x,z)$. No tree structure is required.

Let $m,n\ge 0$ be integers, $\Phi:V\to\mathbb R^m$ and $\Psi:V\to\mathbb R^n$.
The norm $\|\cdot\|_1$ is the sum of absolute coordinate values, zero in dimension zero.
Take real numbers $U\ge 0$, $c>0$ and $a>0$. Assume that

- $\|\Psi(x)-\Psi(y)\|_1\le U d(x,y)$ for all $x,y\in V$;
- $c d(x,y)\le\|\Psi(x)-\Psi(y)\|_1$ for every $i\in I$ and $x,y\in B_i$;
- for every $x,y\in V$ some $i\in I$ satisfies both
  $a d(x,B_i)\le\|\Phi(x)-\Phi(y)\|_1$ and $a d(y,B_i)\le\|\Phi(x)-\Phi(y)\|_1$.

Then, for every $x,y\in V$,

$$
c d(x,y) \le \|\Psi(x)-\Psi(y)\|_1 + \frac{2(U+c)}{a}\|\Phi(x)-\Phi(y)\|_1.
$$

## Depends on

- [Weighted length of a walk](../../paths-cycles-connectivity/walks-and-paths/walk-length.md)

## Proof depends on

- [The weighted simple-path metric and its attainment](weighted-simple-path-metric.md)

## Sources

- TreewidthL1, [`common_bag_comparison`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Main.lean#L85-L127), [`bagDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Anchors.lean#L406-L413), [`walkLength and shortestPathDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L12-L17).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
