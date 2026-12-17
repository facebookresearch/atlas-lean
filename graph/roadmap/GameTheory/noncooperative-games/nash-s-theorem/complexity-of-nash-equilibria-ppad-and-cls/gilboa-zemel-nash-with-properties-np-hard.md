# Gilboa–Zemel: Nash equilibria with prescribed properties are hard, correlated equilibria are easy

For finite normal-form games, deciding whether some Nash equilibrium gives every player at least a given payoff, uses or avoids given strategies, or has large support is NP-hard (NP-complete for two players), and uniqueness is NP-hard (coNP-complete for two players); for correlated equilibria these are linear programs.

**Theorem (Gilboa and Zemel, 1989).** The input is a finite game $G$ in normal form with players $1, \dots, n$, nonempty finite strategy sets $S^i$ and rational payoffs $h^i : S \to \mathbb Q$ on $S = \prod_i S^i$, given by its full payoff tables. For each of the following properties consider the decision problem for Nash equilibria (NE, in mixed strategies) and for correlated equilibria (CE, distributions on $S$ satisfying the linear incentive constraints):

- *max payoff*: given a rational $r$, is there an equilibrium in which every player's expected payoff is at least $r$?
- *uniqueness*: does $G$ have exactly one equilibrium?
- *in a subset*: given subsets $T^i \subseteq S^i$, is there an equilibrium in which every strategy outside $T^i$ has probability zero for every player $i$?
- *containing a subset*: given subsets $T^i \subseteq S^i$, is there an equilibrium in which every strategy in every $T^i$ has positive probability?
- *maximal support*: given an integer $r \ge 1$, is there an equilibrium in which every player uses at least $r$ strategies with positive probability?
- *minimal support*: given an integer $k \ge 1$, is there an equilibrium in which every player uses at most $k$ strategies with positive probability?

Then (main theorem and Table I):

1. The NE versions of max payoff, in a subset, containing a subset and maximal support are NP-hard, already for two-player games, and for two players they are NP-complete. NE uniqueness is NP-hard, and for two players it is coNP-complete; equivalently, deciding whether a two-player game has at least two distinct Nash equilibria is NP-complete. NE minimal support is NP-hard even for two-player zero-sum games, and NP-complete for two players.
2. The CE versions of max payoff, uniqueness, in a subset, containing a subset and maximal support are solvable in time polynomial in the size of the normal form.
3. CE minimal support is NP-complete for any number of players, and NP-hard even for two-player zero-sum games.

## Expansion

The hardness proofs reduce from the clique problem. For a graph on vertices $1, \dots, n$ and an integer $k$, a two-player game with strategies $(1, i)$ and $(2, i)$ for $i = 1, \dots, n$ has a Nash equilibrium giving both players at least $r = 1 + \varepsilon/k$ if and only if the graph has a clique of size $k$; in such an equilibrium both players mix uniformly over the $k$ strategies $(1, j)$ of a clique (Section 3.1, Claims 1–3). Adding a strategy $0$ for each player, with $(0, 0)$ an equilibrium and severe punishment when only one player plays $0$, turns the same construction into the uniqueness reduction (Section 3.2); variants give the subset and support problems, and for zero-sum games Nash and correlated equilibria have the same value and the same usable strategies, which transfers minimal-support hardness to correlated equilibria (Sections 3.6 and 3.7).

For two players, membership in NP uses that once the supports are guessed the Nash conditions are a system of linear inequalities with the payoff matrices as coefficients, so it suffices to consider basic solutions, whose entries are rationals of size polynomial in the input; a NO answer to uniqueness is certified by two distinct such equilibria (Section 3.13). For correlated equilibria, the incentive constraints are linear in the $|S|$ unknowns $p_s$: max payoff and in a subset are linear feasibility problems; uniqueness holds if and only if, for every profile $s$, maximizing and minimizing $p_s$ over the correlated-equilibrium polytope give the same value; and containing a subset and maximal support are decided by averaging the maximizers of $p_s$ over all $s$, which yields a correlated equilibrium with largest possible support (Sections 3.8–3.12). CE minimal support is in NP because a minimal-support correlated equilibrium can be chosen to be a basic solution.

Key unstated prerequisites needed before this node is ready for formalization:

- Mixed Nash equilibria and correlated equilibria of finite games, and the correlated-equilibrium polytope given by linear incentive constraints.
- NP-completeness of the clique problem, and the clique game of Section 3.1 with its Claims 1–3.
- Polynomial-time linear programming, and the polynomial size of basic solutions of rational linear systems.
- For zero-sum games, the coincidence of correlated-equilibrium payoffs with the value and of the strategies usable in correlated and in Nash equilibria.

## Depends on

- [Nash's theorem](../exists-is-mixed-nash.md)
- [CE polytope and linear-programming computation](../../correlated-equilibria/ce-polytope-and-linear-programming-computation.md)

## Proof depends on

- [Nash's theorem](../exists-is-mixed-nash.md)
- [CE polytope and linear-programming computation](../../correlated-equilibria/ce-polytope-and-linear-programming-computation.md)

## Sources

- Itzhak Gilboa and Eitan Zemel, "Nash and correlated equilibria: some complexity considerations", *Games and Economic Behavior* 1(1), 1989, 80–93, [https://doi.org/10.1016/0899-8256%2889%2990006-7](https://doi.org/10.1016/0899-8256%2889%2990006-7) (Section 1.2: the six problems, the main theorem and Table I; Section 2 for the definitions; Sections 3.1–3.13 for the proofs).
