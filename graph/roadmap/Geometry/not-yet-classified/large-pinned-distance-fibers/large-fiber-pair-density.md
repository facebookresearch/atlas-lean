# Proportion of ordered pairs in large pinned distance fibers

For a natural number $n$ and
a real number $s$,

$$F_n(s) = \sup_{P \subset \mathbb R^2,\ |P| = n}
  \frac{\#\{(x, y) \in P^2 : x \ne y,\ k_P(x, y) \ge n^s\}}{n(n-1)},$$

the supremum over all sets $P$ of $n$ points of the Euclidean plane, where $k_P(x, y)$ is the
number of points of $P$ other than $x$ at the distance of $y$ from $x$ (`pinnedFiberCard`). For
$n \ge 2$ each quotient lies in $[0, 1]$. For $n < 2$ the denominator $n(n-1)$ is $0$, and the
convention $a / 0 = 0$ makes $F_n(s) = 0$.

## Sources

- OpenAI, "The weak pinned planar distance theorem", preprint, 23 September 2026, Section 1, for $n \ge 2$ and $s > 0$; an unrefereed preprint.
- The only source given for this statement is OpenAI's published material (OpenAI, "The weak pinned planar distance theorem", 23 September 2026), which we have not read; we have not checked the statement against a source.
