# Difference logic and negative cycles

Let $F$ be a conjunction of difference atoms $x - y \le c$, with rational bounds (valuations over $\mathbb Q$) or with integer bounds (valuations over $\mathbb Z$); a variable $x_0$ fixed to $0$ may be used to express bounds $x \le c$ as $x - x_0 \le c$. Let $G$ be the weighted directed graph whose vertices are the variables of $F$, with an edge from $x$ to $y$ of weight $c$ for each atom $x - y \le c$. Then $F$ is unsatisfiable if and only if $G$ has a cycle of negative total weight. For rational bounds, multiplying all of them by a common positive denominator gives integer weights and preserves the sign of every cycle weight. A negative cycle can then be detected with the Bellman–Ford algorithm, run from an added vertex with an edge of weight $0$ to every vertex, which makes $(|V| + 1)(|E| + |V|)$ relaxation checks on the extended graph.

The variables form a finite set $\{0, \dots, n-1\}$, and $|E|$ counts the atoms with repetition. The criterion is stated with the anchor $x_0$ fixed to $0$, and a negative cycle starts and ends at some variable, so for $n = 0$ these statements are vacuous; the Bellman–Ford statement is not. The extended graph's edge list is exactly the input edges followed by one $0$-weight edge from the added vertex to each variable.

## Sources

- U. Waldmann, *Automated Reasoning II*, lecture notes, Max Planck Institute for Informatics, summer semester 2024, <https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf>, Section 1.8, difference logic and the negative-cycle criterion with the Bellman–Ford bound, pp. 20–21.
