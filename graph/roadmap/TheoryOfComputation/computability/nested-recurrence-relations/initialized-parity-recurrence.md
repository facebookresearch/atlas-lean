# The parity recurrence initialized by a reverse tag system

Let $R=(\Sigma,\delta,d,W_0)$ be a reverse tag system, with alphabet $s_1,\ldots,s_t$, nonempty initial word $W_0=q_1\cdots q_m$, and symbol and pair codes $\alpha$. Put $c_0=\alpha(s_t,s_t)+2$. The integer-valued recurrence $B$ has the following initial conditions. At indices from $0$ through $c_0$ its table is zero except for

$$
B(\alpha(s_i))=1-d(s_i),\qquad
B(\alpha(s_i,s_j))=\alpha(\delta(s_i,s_j))\qquad(1\leq i,j\leq t).
$$

For $1\leq r\leq m$, set $B(c_0+2r-1)=\alpha(q_r)$. Set $B(c_0+2r)=0$ for $1\leq r<m$ and $B(c_0+2m)=2m-2$. After this last initial condition the rule is

$$
B(n)=\begin{cases}
B(n-2)+2B(B(n-1)),&n\text{ even},\\
B\bigl(2B(n-2-B(n-1))+B(n-2)\bigr),&n\text{ odd}.
\end{cases}
$$

## Depends on

- [Reverse tag systems](reverse-tag-system.md)
- [Symbol and ordered-pair codes for a reverse tag system](symbol-and-pair-codes.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §5, the opening recurrence, equation (5), and the table for $B(c_0+k)$.
