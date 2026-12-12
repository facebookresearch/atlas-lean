# Marked reverse tag system of a 2-tag system

Let $T$ be a tag system over a finite alphabet $\Sigma$ with deletion number two, nonempty appendants $\Delta(s)=z_\ell\cdots z_1$ (the letters and $\ell$ depend on $s$), and initial word $W_0=q_1\cdots q_m$. Its marked reverse tag system has the symbols $[z_j]_j$ from every appendant and $[q_i]_1$ from the initial word. Its initial word is $[q_1]_1\cdots[q_m]_1$.

For each appendant $\Delta(s)=z_\ell\cdots z_1$, the production function satisfies

$$
\begin{aligned}
\delta([s]_a,[t]_1)&=[z_\ell]_\ell,\\
\delta([s]_a,[z_j]_j)&=[z_{j-1}]_{j-1} && (2\leq j\leq\ell),
\end{aligned}
$$

for all first and last symbols of the indicated forms in the marked alphabet. The remaining pairs can be assigned arbitrarily. The deletion number of $[s]_j$ is zero for $j>1$ and two for $j=1$.

## Depends on

- [Tag systems and cyclic tag systems](../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Reverse tag systems](reverse-tag-system.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §4, construction before Example 3.
