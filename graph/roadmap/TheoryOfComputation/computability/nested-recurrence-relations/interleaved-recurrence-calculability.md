# Interleaving the parity recurrence in a single nested recurrence

Let $R=(\Sigma,\delta,d,W_0)$ be a reverse tag system with $d(\Sigma)=\{0,2\}$ and initial word of length $m\geq 1$. Take the parity recurrence $B$ initialized for $R$, with table offset $c_0$. The single recurrence of equation (6) is

$$
\begin{aligned}
A(n)={}&A\bigl(n-4-A(A(n-4))\bigr)+4A\bigl(A(n-2)\bigr)\\
       &+A\bigl(2A(n-4-A(n-2))+A(n-4)\bigr).
\end{aligned}
$$

Prescribe $A(h)=B(h)$ for $0\leq h\leq c_0$. For $0\leq n<m$ and $0\leq j<4$, use the following initial values:

$$
A(c_0+4n+j)=\begin{cases}
0,&j=0,2,\\
B(c_0+2n+1),&j=1,\\
2B(c_0+2n+2),&j=3.
\end{cases}
$$

Then $A$ is calculable if and only if $B$ is calculable. If $B$ is calculable, the same four identities hold for **every** $n\geq 0$.

## Depends on

- [Reverse tag systems](reverse-tag-system.md)
- [The parity recurrence initialized by a reverse tag system](initialized-parity-recurrence.md)
- [Calculability of a recurrence from initial conditions](recurrence-calculability.md)

## Proof depends on

- [The parity recurrence records each reverse tag step](parity-recurrence-simulation.md)
- [Calculability of the parity recurrence and reverse tag halting](parity-calculability-and-halting.md)
- [Symbol and ordered-pair codes for a reverse tag system](symbol-and-pair-codes.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §6, equations (6) and (7) and Theorem 3.
