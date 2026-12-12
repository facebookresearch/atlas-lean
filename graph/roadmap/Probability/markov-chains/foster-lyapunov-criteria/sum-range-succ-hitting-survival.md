# First-step equation of the partial sums

For a matrix $P$, a set $A$, $x \notin A$ and
$n \in \mathbb{N}$, the partial sums of $t \mapsto \mathrm{hittingSurvival}\,P\,A\,t\,x$ satisfy

$$\sum_{t < n+1} \mathrm{hittingSurvival}\,P\,A\,t\,x = 1 + \sum_y P(x, y) \sum_{t < n}
\mathrm{hittingSurvival}\,P\,A\,t\,y.$$

## Sources

- derived here, from the recursion defining `hittingSurvival`.
