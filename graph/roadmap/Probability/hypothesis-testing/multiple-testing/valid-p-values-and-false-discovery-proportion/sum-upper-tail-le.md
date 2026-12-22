# Validity of a discrete upper-tail p-value

Let $s$ be a finite set with nonnegative masses $q_x$ and a statistic $T : s \to \mathbb{R}$, and let $p(x) = \sum_{y \in s,\ T(x) \le T(y)} q_y$. Then for every $t \ge 0$

$$\sum_{x \in s,\ p(x) \le t} q_x \le t.$$

When $q$ is a probability mass function on $s$ and $T$ a test statistic, $p(x)$ is the upper-tail p-value of $x$, and the inequality says that the test rejecting when $p \le t$ has level $t$.
