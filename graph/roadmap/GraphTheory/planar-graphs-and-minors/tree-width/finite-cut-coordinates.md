# Finite cut distances as sums of absolute coordinate differences

Let $V$ be any set and $I$ a finite index set, possibly empty. For each $i\in I$
let $w_i$ be a nonnegative real number and $b_i:V\to\{0,1\}$ a function.
There are an integer $m\ge 0$ and a map $F:V\to\mathbb R^m$ such that, for
all $x,y\in V$,

$$
\|F(x)-F(y)\|_1=\sum_{i\in I\,:\,b_i(x)\ne b_i(y)} w_i.
$$

The norm $\|\cdot\|_1$ is the sum of absolute coordinate values, zero in dimension zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- TreewidthL1, [`cutDistance and finite_cut_realization`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/BagLabels.lean#L402-L429).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
