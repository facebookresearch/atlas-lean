# Even-Dar–Mansour–Nadav: no-regret play in socially concave games approaches Nash equilibrium

In a socially concave game, if every player's sequence of actions has vanishing external regret, the running average of the action profiles is an approximate Nash equilibrium with error tending to zero, so every limit point of these averages is a Nash equilibrium; the averages need not converge to a single point.

**Theorem (Even-Dar, Mansour and Nadav, 2009).** Let $G$ be a game with players $N = \{1, \dots, n\}$, $n \ge 1$, nonempty action sets $X_i$ that are convex subsets of Euclidean spaces, and utilities $u_i : X_1 \times \cdots \times X_n \to \mathbb R$. Call $G$ *socially concave* if (A1) there are coefficients $\lambda_1, \dots, \lambda_n > 0$ with $\sum_i \lambda_i = 1$ such that $g(x) = \sum_i \lambda_i u_i(x)$ is concave in the joint action $x$, and (A2) for every player $i$ and every $x_i \in X_i$, the function $x_{-i} \mapsto u_i(x_i, x_{-i})$ is convex. A profile $x$ is an $\varepsilon$-Nash equilibrium if $u_i(x) \ge u_i(y_i, x_{-i}) - \varepsilon$ for every player $i$ and every $y_i \in X_i$. Let $x^1, x^2, \dots$ be any sequence of action profiles, and let

$$
R_i(T) = \sup_{y_i \in X_i} \sum_{t=1}^{T} u_i(y_i, x^t_{-i}) - \sum_{t=1}^{T} u_i(x^t)
$$

be the external regret of player $i$ after $T$ rounds, and assume that every $R_i(T)$ is finite, as it is for instance when every $u_i$ is bounded above. (Without this assumption the conclusion fails: for one player with $X = \mathbb R$, $u(x) = x$ and the constant sequence $x^t = 0$, both conditions hold but $R(T) = +\infty$ and no profile is an $\varepsilon$-Nash equilibrium.) Then for every $T \ge 1$ the average profile $\bar x^T = \frac1T \sum_{t=1}^{T} x^t$ is an $\varepsilon_T$-Nash equilibrium with

$$
\varepsilon_T = \frac{1}{\lambda_{\min} T} \sum_{j=1}^{n} \lambda_j R_j(T), \qquad \lambda_{\min} = \min_j \lambda_j .
$$

Consequently, if every player has vanishing average regret, $R_i(T)/T \to 0$, then $\varepsilon_T \to 0$; if moreover each $X_i$ is compact and each $u_i$ is continuous, then every limit point of $(\bar x^T)$ is a Nash equilibrium and the distance from $\bar x^T$ to the (closed, nonempty) set of Nash equilibria tends to $0$. The sequence $(\bar x^T)$ itself need not converge: in a game with all utilities identically zero and an action set with at least two points, every action sequence has zero regret, and alternating blocks of two different actions with rapidly growing lengths gives averages with two limit points.

## Expansion

The bound follows from two chains of inequalities, which together form the weighted sum of deviation gaps. Fix a player $i$ and a deviation $y_i$. By (A2) and Jensen's inequality, $u_i(y_i, \bar x^T_{-i}) \le \frac1T \sum_t u_i(y_i, x^t_{-i}) \le \frac1T \bigl(\sum_t u_i(x^t) + R_i(T)\bigr)$. For a lower bound on $u_i(\bar x^T)$, apply the same estimate to every other player $j$ with the deviation $y_j = \bar x^T_j$, which gives $u_j(\bar x^T) \le \frac1T \bigl(\sum_t u_j(x^t) + R_j(T)\bigr)$, and combine it with concavity of $g$ from (A1): $\sum_j \lambda_j u_j(\bar x^T) \ge \frac1T \sum_t \sum_j \lambda_j u_j(x^t)$. Subtracting the bounds for $j \ne i$ yields $\lambda_i u_i(\bar x^T) \ge \frac{\lambda_i}{T} \sum_t u_i(x^t) - \frac1T \sum_{j \ne i} \lambda_j R_j(T)$. Hence the gain of player $i$ from deviating is at most $\frac{1}{\lambda_i T} \sum_j \lambda_j R_j(T)$.

Taking $y_i = \bar x^T_i$ shows that this weighted sum $\sum_j \lambda_j R_j(T)$ is nonnegative, so replacing $\lambda_i$ by $\lambda_{\min}$ gives the uniform bound $\varepsilon_T$. For the limit statement, a limit point of $\varepsilon_T$-Nash profiles with $\varepsilon_T \to 0$ is a Nash equilibrium by continuity, the Nash set is closed, and compactness turns "every limit point is Nash" into convergence of the distance to the Nash set; nonemptiness of that set follows because limit points exist.

Key unstated prerequisites needed before this node is ready for formalization:

- Concave games with compact convex action sets and continuous utilities, and Jensen's inequality for averages of finitely many points.
- External regret of an arbitrary action sequence against fixed deviations, and its nonnegativity in the weighted form used above.
- Closedness of the set of Nash equilibria and the passage from limit points to distance convergence on a compact set.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eyal Even-Dar, Yishay Mansour and Uri Nadav, "On the convergence of regret minimization dynamics in concave games", *Proceedings of the 41st Annual ACM Symposium on Theory of Computing (STOC 2009)*, 2009, 523–532, [https://doi.org/10.1145/1536414.1536486](https://doi.org/10.1145/1536414.1536486) (main theorem on socially concave games, stated in the abstract).
- Omer Madmon, Idan Pipano, Itamar Reinman and Moshe Tennenholtz, "On the Convergence of No-Regret Dynamics in Information Retrieval Games with Proportional Ranking Functions", *The Thirteenth International Conference on Learning Representations (ICLR 2025)*, 2025, [https://proceedings.iclr.cc/paper_files/paper/2025/file/98b89a6e3e53eb97960fbd8d3bff37be-Paper-Conference.pdf](https://proceedings.iclr.cc/paper_files/paper/2025/file/98b89a6e3e53eb97960fbd8d3bff37be-Paper-Conference.pdf) (Definition 1, restating the definition of socially concave games from the previous source, and Theorem 1, restating its bound on $\varepsilon_T$).
