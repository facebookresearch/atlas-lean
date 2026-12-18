# Deciding blocked inputs gives dense convergence extensions

Let $\mathcal A$ be a computable structure on $\mathbb N$ in a computable first-order language. Let $P$ be the finite tuples of distinct elements of $\mathcal A$, including the empty tuple, ordered by initial-segment extension $\preceq$. Fix an effective listing $(\theta_i)_{i\in\mathbb N}$ of atomic formulas in which $\theta_i$ uses only variables among $x_0,\ldots,x_i$. For $\bar r\in P$ of length $m$, let $D_{\mathcal A}(\bar r)$ be the length-$m$ string giving the truth of $\theta_i$ at $x_j=r_j$ for $i<m$. Write $\Gamma^{D_{\mathcal A}(\bar r)}(n)\downarrow$ if the oracle program $\Gamma$ halts on input $n$ using only bits of that string, and write $\uparrow$ otherwise. Define

$$
Q=\{\bar q\in P : \exists n\in\mathbb N\;\forall\bar r\in P\;(\bar q\preceq\bar r\ \Longrightarrow\ \Gamma^{D_{\mathcal A}(\bar r)}(n)\uparrow)\}.
$$

Let $g:\mathbb N\to\mathbb N$ be a bijection, and let $\mathcal B$ be the structure on $\mathbb N$ obtained by transporting $\mathcal A$ along $g$, so that $g:\mathcal B\to\mathcal A$ is an isomorphism. Use the same listing to code $D(\mathcal B)$ under $x_j=j$. Assume $\Gamma^{D(\mathcal B)}$ is total and some finite prefix $\bar p$ of $g$ decides $Q$, meaning that either $\bar p\in Q$ or no extension of $\bar p$ in $P$ belongs to $Q$. Then for every $\bar q\in P$ extending $\bar p$ and every $n\in\mathbb N$, there is an $\bar r\in P$ extending $\bar q$ such that $\Gamma^{D_{\mathcal A}(\bar r)}(n)\downarrow$.

## Depends on

- [Computably categorical structures](computably-categorical-structure.md)

## Proof depends on

None.

## Sources

- A. Montalbán, Computable Structure Theory: Within the Arithmetic, Perspectives in Logic, Cambridge University Press (2021), doi:10.1017/9781108525749; Part 1 draft compiled June 25, 2019, Definition IV.1, p. 57, and proof of Claim VIII.4.1, argument for Q2, p. 128.
