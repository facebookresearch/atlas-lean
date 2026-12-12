# Correlated equilibria of succinct games of polynomial type are computable in polynomial time

For succinctly represented games with polynomially many players and actions in which expected utilities under product distributions are computable in polynomial time, an exact rational correlated equilibrium with polynomial support can be computed in polynomial time; optimizing over correlated equilibria is NP-hard for most such classes.

**Theorem (Papadimitriou and Roughgarden, 2008; Jiang and Leyton-Brown, 2015).** A *succinct game* is given by a set of efficiently recognizable inputs $z$ and two polynomial-time algorithms: one returns from $z$ the number $n \ge 2$ of players and the numbers $t_1, \dots, t_n \ge 2$ of their strategies (so the strategy set of player $p$ is $S_p = \{1, \dots, t_p\}$, listed explicitly), and the other returns from $z$, a player $p$ and a profile $s$ the integer utility $u^p_s$. The game has *polynomial type* if $n$ and all $t_p$ are bounded by a polynomial in the input length $|z|$, and it has the *polynomial expectation property* if there is a polynomial-time algorithm that, given $z$, a player $p$ and a product distribution on profiles with rational coefficients, returns the expected utility of $p$ under it. A correlated equilibrium is a distribution $x$ on profiles satisfying, for every player $p$ and every two strategies $i, j \in S_p$, the incentive constraint $\sum_{s_{-p}} (u^p_{i s_{-p}} - u^p_{j s_{-p}})\, x_{i s_{-p}} \ge 0$; there are at most $\sum_p t_p^2$ such constraints.

1. (Exact computation; Jiang and Leyton-Brown, Theorem 4.5.) For every succinct game of polynomial type with the polynomial expectation property there is a polynomial-time algorithm that, given $z$ and access to the expectation algorithm, outputs an exact correlated equilibrium with rational probabilities, as an explicit list of at most $1 + \sum_p |S_p|(|S_p| - 1)$ pure profiles with their probabilities.
2. (Classes; Papadimitriou and Roughgarden, Theorem 4.2 and Section 4.) Graphical games, polymatrix games, hypergraphical games, congestion games, local effect games, facility location games, network design games, scheduling games and symmetric games, in the representations of the paper, have polynomial type and the polynomial expectation property.
3. (Optimization; Papadimitriou and Roughgarden, Theorems 5.8–5.10.) A correlated equilibrium maximizing a given linear function of the players' expected payoffs can be computed in polynomial time for anonymous games and for graphical games of bounded tree-width, whereas computing a correlated equilibrium that maximizes the sum of the players' expected payoffs is NP-hard for bounded-degree bipartite graphical games, polymatrix games, hypergraphical games, congestion games, local effect games, facility location games, network design games and scheduling games.

## Expansion

The existence argument of Hart and Schmeidler is made constructive. The linear program "find $x \ge 0$ with $\sum_s x_s = 1$ satisfying the incentive constraints" has exponentially many variables but polynomially many constraints, so its dual has polynomially many variables $y \ge 0$ and exponentially many constraints, one per pure profile. For every $y \ge 0$ some product distribution violates no dual constraint in expectation (Lemma 3.2 of Papadimitriou and Roughgarden), so the dual is infeasible, and running the ellipsoid method on it produces polynomially many cuts whose primal counterpart is a feasible correlated equilibrium. Stein, Parrilo and Ozdaglar showed that the original version, whose cuts are product distributions, need not yield an exact correlated equilibrium (it does yield approximate ones). Jiang and Leyton-Brown derandomize the separation oracle by the method of conditional probabilities, using the expectation algorithm to compute conditional expectations, so that every cut is a pure profile $s$ with $(U_s)^{\mathsf T} y \ge 0$ (Lemma 4.2); the primal linear program restricted to these polynomially many profiles is then solved exactly, and a basic optimal solution has the stated support bound.

The optimization results use a reduced form of the game: for anonymous games and bounded-tree-width graphical games the separation problem over the reduced form is solved by min-cost flow and by dynamic programming (Theorems 5.7–5.9), while the hardness results reduce from exact cover by three-sets through the existence of a strategy profile in which every player gets its maximum possible payoff (Lemma 5.11, Theorem 5.10).

Key unstated prerequisites needed before this node is ready for formalization:

- Succinct game representations, polynomial type, and the polynomial expectation property for rational product distributions.
- The correlated-equilibrium linear program, its dual, and the Hart–Schmeidler lemma that every dual vector is answered by a product distribution.
- The ellipsoid method with a separation oracle, including the precision bounds needed to certify infeasibility of the dual.
- Derandomization by conditional expectations over product distributions, and extraction of a basic solution with bounded support.
- The reduced forms and the separation algorithms for anonymous and bounded-tree-width graphical games, and the reduction from exact cover by three-sets.

## Depends on

- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Proof depends on

- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Sources

- Christos H. Papadimitriou and Tim Roughgarden, "Computing correlated equilibria in multi-player games", *Journal of the ACM* 55(3), 2008, Article 14, [https://doi.org/10.1145/1379759.1379762](https://doi.org/10.1145/1379759.1379762) (Section 2 for succinct games and polynomial type; Section 4 for the polynomial expectation property and Theorem 4.2; Theorems 5.7–5.10 and Lemma 5.11).
- Albert Xin Jiang and Kevin Leyton-Brown, "Polynomial-time computation of exact correlated equilibrium in compact games", *Games and Economic Behavior* 91, 2015, 347–359, [https://doi.org/10.1016/j.geb.2013.02.002](https://doi.org/10.1016/j.geb.2013.02.002) (main theorem, stated in the abstract; the discussion of the precision issue raised by Stein, Parrilo and Ozdaglar is in Section 1.1).
- Albert Xin Jiang and Kevin Leyton-Brown, "Polynomial-time computation of exact correlated equilibrium in compact games", [arXiv:1011.0253v1](https://arxiv.org/abs/1011.0253v1) (Section 2 for the assumptions; Lemma 4.2, Corollary 4.3 and Theorem 4.5).
