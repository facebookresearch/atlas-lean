# Svensson's equity among generations

There exists a complete ordering of infinite utility streams that respects strong Pareto and is indifferent to finite permutations of generations. On domains containing all binary streams, no ordering with these two properties has a real-valued representation.

**Setting.** Let $Y\subseteq\mathbb{R}$ be nonempty and $X=Y^{\mathbb{N}}$. For $x,y\in X$ write $x\ge y$ if $x_t\ge y_t$ for all $t$, and $x>y$ if moreover $x\neq y$. Let $\Pi$ be the group of permutations of $\mathbb{N}$ moving only finitely many coordinates, acting by $(x\circ\pi)_t=x_{\pi(t)}$.

**Theorem (Svensson 1980).** There is a complete preorder $\succeq$ on $X$ such that

$$
x>y\ \Longrightarrow\ x\succ y\qquad\text{and}\qquad x\circ\pi\sim x\ \ \text{for all } \pi\in\Pi .
$$

**Proof.** Define $x\succeq_0 y$ if $x\circ\pi\ge y$ for some $\pi\in\Pi$. Since $\Pi$ is a group, $\succeq_0$ is reflexive and transitive, and $x\succ_0 y$ holds when $x\circ\pi>y$ for some $\pi$; in particular $x>y$ gives $x\succ_0 y$, and $x\circ\pi\sim_0 x$. By Szpilrajn's extension theorem for preorders, which uses the axiom of choice, $\succeq_0$ extends to a complete preorder $\succeq$ preserving its strict and indifference parts.

**Conventions.** When $Y\supseteq[0,1]$, no such ordering is representable by a real-valued function, by the Basu-Mitra theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- Svensson, L.-G. (1980). [Equity Among Generations](https://doi.org/10.2307/1912181). Econometrica 48, 1251.
