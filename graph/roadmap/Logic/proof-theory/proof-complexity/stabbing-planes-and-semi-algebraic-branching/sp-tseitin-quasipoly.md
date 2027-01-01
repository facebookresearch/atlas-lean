# Stabbing planes refute Tseitin formulas in quasi-polynomial size

Let $H = (V, E)$ be a connected simple graph with $n$ vertices and maximum degree $\Delta$. Number its edges in any order, and let $\ell : V \to \{0,1\}$ be a charge function of odd total weight. The **Tseitin formula** $\mathrm{Tseitin}(H, \ell)$ has one bit $x_e$ per edge. At each vertex $v$, write $I_v$ for its incident edges and $d = |I_v|$. For each $A \subseteq I_v$ with $|A| \not\equiv \ell(v) \pmod 2$, include the clause

$$
\sum_{e \in I_v \setminus A} x_e - \sum_{e \in A} x_e \ge 1 - |A|.
$$

This excludes the local assignment whose ones are exactly $A$. There are at most $2^{\max(d-1,0)}$ clauses at $v$, each of width $d$. An assignment satisfies them exactly when $\sum_{e \in I_v} x_e \equiv \ell(v) \pmod 2$. Summing all vertex constraints counts each edge twice but the charges once, so the formula is unsatisfiable. (This is the graph parity formula, not the Tseitin transformation of a Boolean formula into a CNF with gate variables.)

There is a universal natural number $C$ such that every such formula has a [stabbing planes](stabbing-planes-system.md) refutation of size at most $2^{C L^2 + \Delta}$ and depth at most $\Delta L^2$, where $L = \lceil\log_2 n\rceil$. When $n=1$, the vertex has charge one and contributes the empty clause, and the depth bound is zero.

## Proof sketch

For $U \subseteq V$ let $\mathrm{Cut}(U)$ be the edges with exactly one endpoint in $U$. The refutation maintains a set $U$ of vertices, initially $V$, together with queried inequalities that fix $\sum_{e \in \mathrm{Cut}(U)} x_e = k$ for some $k \not\equiv \sum_{v \in U} \ell(v) \pmod 2$; the constraints inside $U$ then contradict each other. Split $U$ into halves $U_1, U_2$. Threshold queries $\sum_{e \in \mathrm{Cut}(U_1, U_2)} x_e \ge \beta$ and $\sum_{e \in \mathrm{Cut}(U_1)} x_e \ge \gamma$ determine both values in two binary-search trees, and the identity $|\mathrm{Cut}(U_1)| + |\mathrm{Cut}(U_2)| = |\mathrm{Cut}(U)| + 2|\mathrm{Cut}(U_1, U_2)|$ then fixes the value $\delta$ on $\mathrm{Cut}(U_2)$, with $\delta + \gamma = k + 2\beta$. Leaves with $\delta$ out of range are refuted by the bounds $0 \le x_e \le 1$; otherwise one of $U_1, U_2$ has boundary value of the wrong parity, and the refutation recurses there. After $\log n$ halvings $U$ is a single vertex $v$ with its boundary sum fixed to a value of the wrong parity; querying $x_e \ge 1$ or $x_e \le 0$ for each of its at most $\Delta$ incident edges forces Boolean values, and each leaf then contradicts either the fixed sum or a clause of the constraint at $v$.

## Sources

- P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi and R. Robere, *Stabbing Planes*, [arXiv:1710.03219v3](https://arxiv.org/abs/1710.03219v3) (2023), p. 7 and Theorem 6, p. 8 (not read; unverified).
