# Negation of Erdős Problem 574, as a statement

It is not the case that for every natural number $k \ge 2$ the
ratio $\mathrm{ex}(n; \{C_{2k-1}, C_{2k}\}) / (n/2)^{1 + 1/k}$ tends to $1$ as $n \to \infty$.
Here $\mathrm{ex}(n; \{C_{2k-1}, C_{2k}\})$ is the extremal number: the supremum of the numbers
of edges of simple graphs on $n$ vertices that contain no copy of the cycle graph $C_{2k-1}$ and
no copy of the cycle graph $C_{2k}$.

Füredi and Simonovits (arXiv:1306.5167, Construction 4.28, which they credit to Lazebnik, Ustimenko
and Woldar) write: "Consider a bipartite graph $G[A,B]$ of girth exceeding $2k$. Replace each vertex
of $A$ by $k-1$ new vertices with the same neighborhood. Then the new graph $G[(k-1)A,B]$ is still
$C_{2k}$-free. In particular, starting with the girth 12 bipartite graph of Theorem 4.23 (here
$k=5$) one gets a graph of about $5q^{5}$ vertices and about $4q^{6}$ edges, implying
$\mathbf{ex}(n,C_{10}) \geq 4(n/5)^{6/5} > 0.5798n^{6/5}$ for infinitely many $n$."

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- Zoltán Füredi and Miklós Simonovits, The history of degenerate (bipartite) extremal graph problems, in Erdős Centennial, Bolyai Soc. Math. Stud. 25 (2013), arXiv:1306.5167, https://arxiv.org/abs/1306.5167.
