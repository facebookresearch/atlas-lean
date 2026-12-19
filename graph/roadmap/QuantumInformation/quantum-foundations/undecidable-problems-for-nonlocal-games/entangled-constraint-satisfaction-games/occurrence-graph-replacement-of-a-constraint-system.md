# Occurrence-graph replacement of a constraint system

**Definition (Culf, Mastel, Paddock and Spirig, Definition 24).** Let $S$ be a constraint system on a variable set $X$, with constraints $(V_i,C_i)$ indexed by $i\in[m]=\{1,\dots,m\}$. Here $V_i\subseteq X$ is the scope of constraint $i$, and $C_i$ is its set of allowed assignments $V_i\to\mathbb Z_k$, where $k$ is the alphabet size. Let $G=(G_n)_{n\ge 1}$ be a sequence of undirected graphs with $G_n=([n],E_n)$ and $[n]=\{1,\dots,n\}$.

For each variable $x$ occurring in a constraint, let $I_x=\{i:x\in V_i\}$, put $n_x=|I_x|$, and choose a bijection $r_x:I_x\to[n_x]$. The $G$-replacement $S|_G$ has a separate variable $x_i$ for each $x\in X$ and $i\in I_x$. Its indexed constraints are:

- For each $i\in[m]$, a copy of constraint $i$ on $\{x_i:x\in V_i\}$, with the allowed assignments transported by $x\mapsto x_i$.
- For each $x$ with $n_x>0$ and each edge $\{u,v\}\in E_{n_x}$, an equality constraint requiring $x_{r_x^{-1}(u)}$ and $x_{r_x^{-1}(v)}$ to have the same value.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, “The quantum smooth label cover problem is undecidable,” *ICALP 2026*, LIPIcs 374, article 71, <https://doi.org/10.4230/LIPIcs.ICALP.2026.71>: Section 4, Definition 24, pp. 71:18–71:19 (the constraint-system construction, without the sampling distribution).
