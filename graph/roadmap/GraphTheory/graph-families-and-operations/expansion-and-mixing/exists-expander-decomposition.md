# Existence of sparse expander decompositions

For every finite undirected multigraph with $m\ge 2$ labelled edges and every $0\lt \varphi<1$,
there is a partition of all vertices into nonempty parts whose ordinary induced subgraphs have
conductance at least $\varphi$. The sum of the part boundary sizes is at most
$8\varphi m\log_2 m$, counting each inter-part edge twice. Parallel edges count separately,
a self-loop contributes one to the degree, and conductance is one when no cut has positive
volume on both sides.

## Sources

- T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and Simpler*, [§1, Observation 1.1 and its proof, pp. 1–2](https://arxiv.org/pdf/1812.08958v2#page=2). The observation is stated with $\log n$; its charging argument bounds crossing edges using $\log m$. The explicit constant for the boundary sum is proved here.
