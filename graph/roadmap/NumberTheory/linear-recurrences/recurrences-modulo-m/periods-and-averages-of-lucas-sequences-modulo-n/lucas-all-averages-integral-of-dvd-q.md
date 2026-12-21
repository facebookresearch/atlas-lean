# Integral averages when $n$ divides $Q$

Let $U$ be the Lucas sequence with parameters $P$
and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$, and let $S'(U)$ be
the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo $n$
divides $n$ and $n \mid U_1 + \dots + U_n$. Say that a natural number $x$ has integral averages
if $x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Let $n \in \mathbb{N}$ divide $Q$, and suppose that either
$P \equiv 1 \pmod n$, or $n$ is even and $P \equiv -1 \pmod n$. Then for every $m \in S'(U)$,
both $n$ and $mn$ have integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $n \mid Q$ is the paper's $n \mid b$.

## Sources

- Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.10.

The source assumes $n > 1$; the cases $n = 0$ (vacuous since $Q \ne 0$) and $n = 1$ are derived here.
