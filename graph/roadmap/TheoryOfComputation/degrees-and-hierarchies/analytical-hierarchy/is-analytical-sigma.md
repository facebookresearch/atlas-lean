# The analytical class $\Sigma^1_n$

Let $P\subseteq\mathbb N$ and $n\in\mathbb N$.

- $P\in \Sigma^1_0$ exactly when $P$ belongs to the [arithmetical class $\Sigma_j$](../arithmetical-hierarchy/is-sigma.md)
  for some $j\in\mathbb N$.
- For $n\ge 1$, $P\in \Sigma^1_n$ exactly when there is a [prenex oracle formula](analytical-formula.md) with no free
  functions and one free number such that, for every $x\in\mathbb N$, $x\in P$ if and only if the formula
  [holds at $x$](analytical-hierarchy.md). Its [reduced prefix](function-prefix.md) must begin with $\exists$
  and have exactly $n-1$ [alternations](alternations.md).
