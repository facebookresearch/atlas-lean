# $c$-cyclical monotonicity of transport plan supports

A subset $\Gamma \subseteq X \times Y$ is $c$-cyclically monotone if no finite cyclic permutation of targets reduces the sum of transport costs, providing the geometric optimality condition for supports of Kantorovich transport plans.

Let $X$ and $Y$ be nonempty sets and let $c : X \times Y \to \mathbb{R}$ be a cost function. A subset $\Gamma \subseteq X \times Y$ is **$c$-cyclically monotone** if for every integer $N \ge 1$, every $N$-tuple of pairs $(x_1, y_1), \dots, (x_N, y_N) \in \Gamma$, and every permutation $\sigma$ of $\{1, \dots, N\}$ (equivalently, for the single cyclic shift $y_{N+1} := y_1$),

$$
\sum_{i=1}^N c(x_i, y_i) \le \sum_{i=1}^N c\bigl(x_i, y_{\sigma(i)}\bigr).
$$

*Formalization note.* The Lean states the condition for every permutation and does not state its equivalence with the single cyclic shift.

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 5, Definition 5.1.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 1.6.2.
