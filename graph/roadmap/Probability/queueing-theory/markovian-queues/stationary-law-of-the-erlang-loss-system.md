# Stationarity of the Erlang loss distribution and the Erlang-B recursion

Let $c \ge 0$ be an integer, $\lambda \ge 0$, $\mu > 0$ and $a = \lambda/\mu$. Let $Q$ be a rate matrix on $\{0, \dots, c\}$ with $Q(n, n+1) = \lambda$ for $n < c$, $Q(n, n-1) = n\mu$ for $n \ge 1$, and no other nonzero off-diagonal entries. The [Erlang loss distribution](erlang-loss-formula.md) $\pi_n = (a^n/n!)/\sum_{j=0}^{c} a^j/j!$ (with $a^0/0! = 1$ even when $a = 0$; for $c = 0$, the point mass at $0$) is a probability vector in detailed balance with $Q$, hence $\pi e^{tQ} = \pi$ for every $t \ge 0$; for $\lambda > 0$ the chain is irreducible and $\pi$ is its unique stationary distribution. The full-state mass $B(c, a) = \pi_c$ satisfies $B(0, a) = 1$ and $B(c, a) = aB(c-1, a)/(c + aB(c-1, a))$ for $c \ge 1$; for $a = 0$ this gives $B(c, 0) = 0$ for $c \ge 1$.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §11.2 (Example 11.2.1, formula (11.2)) and §11.3 (recursion (11.3) with $B(0, \rho) = 1$), pp. 115–116. The source gives the equilibrium masses and the recursion; the semigroup identity, the uniqueness for $\lambda > 0$ and the case $a = 0$ are derived here.
