# Totally mixed equilibria of the Horner-chain game encode the zero set

Let
$F_1, \dots, F_r$ be real polynomials in $n$ variables, none of them constant, whose common zeros
lie in the open simplex $\{x : x_i > 0 \text{ for all } i,\ \sum_i x_i < 1\}$, let $d_{ij}$ be the
highest power of $x_i$ in $F_j$ and $D = \sum_j \bigl(\prod_i (1 + d_{ij}) - 1\bigr)$, and let $G$
be Datta's Horner-chain game of $F_1, \dots, F_r$ for constants $s_t \ne 0$ and $\delta_t$ such
that, at every common zero $x$, the rescaled Horner values $(v_t(x) - \delta_t)/s_t$ of the
intermediate steps $t$, where $v_t(x)$ is the value of the step at $x$, are positive with sum less
than $1$. A profile of weights $a_0, a_1, \dots, a_n$ of the first player, $b_0$ and $b_t$ of the
second and $c_0$ and $c_t$ of the third is that of a totally mixed Nash equilibrium of $G$ exactly
when
- $x = (a_1, \dots, a_n)$ satisfies $F_j(x) = 0$ for all $j$, and $a_0 = 1 - \sum_i a_i$;
- the second player's weights are the rescaled Horner values $b_t = (v_t(x) - \delta_t)/s_t$, and
  $b_0 = 1 - \sum_t b_t$;
- the third player's weights $c_t$ equal $1/(D + 1)$, except at the last steps of the chains of
  the $F_j$ with $j > n$, $\max(r - n, 0)$ of them, where they are constrained only by $c_t > 0$,
  together with $c_0 > 0$ and $c_0 + \sum_t c_t = 1$.

Source's version: Theorem 5 states, with $D = -1 + \sum_j \prod_i (1 + d_{ij})$ and no condition
on constancy, that some three-player game with $n + 1$, $D - m + 1$ and $D + 1$ pure strategies has
its set of totally mixed equilibria isomorphic to the zero set. Its proof builds the game from
$\prod_i (1 + d_{ij}) - 1$ chain equations for each $F_j$, solves them one step at a time to set the
second player's weights at each point of the zero set, and pins weights of the third player to
$1/D$, leaving $m - n$ of them free when $m > n$. Here $D$ counts the proof's equations, which is
Theorem 5's $D$ only for $m = 1$; no $F_j$ is constant, since a constant $F_j$ has no step and
nothing would encode $F_j = 0$; and the weights are pinned to $1/(D + 1)$, since $1/D$ leaves the
third player's slack weight $0$ when $m \le n$.

## Sources

- Ruchira S. Datta, "Universality of Nash equilibria", *Mathematics of Operations Research* 28(3) (2003), 424–432, Theorem 5 and its proof (numbering of arXiv:math/0301001, the version read).
