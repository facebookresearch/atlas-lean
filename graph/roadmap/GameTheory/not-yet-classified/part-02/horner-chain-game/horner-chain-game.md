# Datta's three-player Horner-chain game

Let $F_1, \dots, F_r$ be real polynomials in $n$
variables, none of them constant, let $d_{ij}$ be the highest power of $x_i$ in $F_j$, and set
$D = \sum_{j=1}^r \bigl(\prod_{i=1}^n (1 + d_{ij}) - 1\bigr)$. Expanding each $F_j$ by Horner's
rule one variable at a time, in the first variable with coefficients that are polynomials in the
others, which are expanded in the same way, gives a chain of $D$ steps, each multiplying an
earlier step's value or a constant by a variable and adding another earlier step's value or a
constant. The last step of the chain of $F_j$ computes $F_j$; the other $D - r$ steps are the
intermediate steps. *Datta's Horner-chain game* is the three-player game in which
- the first player has $n + 1$ pure strategies, a slack strategy and one strategy for each
  variable, whose weights $a_1, \dots, a_n$ play the role of $x_1, \dots, x_n$;
- the second player has $D - r + 1$ pure strategies, a slack strategy and one strategy for each
  intermediate step $t$, whose weight $b_t$ stands for the value $s_t b_t + \delta_t$ of the step,
  for given constants $s_t$ and $\delta_t$;
- the third player has $D + 1$ pure strategies, a slack strategy and one strategy for each step $t$,
  with weights $c_0$ and $c_t$.

Each pure strategy has a prescribed cost, a polynomial in the weights. A slack strategy costs $0$.
The third player's strategy $t$ costs the chain equation of the step $t$ in $a$ and the rescaled
$b$: the value $s_t b_t + \delta_t$ of an intermediate step, or $0$ for the last step of a chain,
minus the variable times the first operand plus the second, where an operand is a constant or the
value $s_u b_u + \delta_u$ of an intermediate step $u$. The second player's strategy $t$ costs
$c_t - 1/(D + 1)$. The first player's strategy $i$ costs $c_t - 1/(D + 1)$ for the last step $t$ of
the chain of $F_i$ when $i \le r$, and $0$ when $i > r$. The game's cost of a pure profile to a
player is the prescribed cost of the player's strategy, evaluated at the profile's vertex (each
player's weight $1$ on her strategy in the profile and $0$ on her other strategies).

## Sources

- introduced here, for the game of Ruchira S. Datta, "Universality of Nash equilibria", *Mathematics of Operations Research* 28(3) (2003), 424–432 (the proof of Theorem 5), which is built there for $m$ polynomial equations from the same chain equations, with the third player's weights pinned to $1/D$ (numbering of arXiv:math/0301001, the version read).
