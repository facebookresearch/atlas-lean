# Three overlapping open intervals have one covered by the other two

Let $I_1 = (a_1, b_1)$, $I_2 = (a_2, b_2)$, and $I_3 = (a_3, b_3)$ be bounded open intervals in
$\mathbb{R}$ with $a_k < b_k$ for each $k \in \{1, 2, 3\}$. If there exists a point
$x \in I_1 \cap I_2 \cap I_3$, then at least one of the three intervals is contained in the union
of the other two: there exists $k \in \{1, 2, 3\}$ such that

$$
I_k \subseteq \bigcup_{j \in \{1, 2, 3\} \setminus \{k\}} I_j.
$$

The intervals need not be distinct and may share endpoints. No measure enters.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md):
  a bounded open interval $(a, b)$ with $a < b$ is the open ball of radius $(b - a)/2$ about
  $(a + b)/2$.

## Proof depends on

None.

## Sources

- The statement and its proof are derived here.
