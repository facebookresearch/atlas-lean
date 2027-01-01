# Stopping simple stochastic games reduce to semidefinite feasibility

Deciding whether a state of a stopping simple stochastic game has value at least $1/2$ reduces in polynomial time to the feasibility problem
for semidefinite programs.

Here a simple stochastic game is played on a finite directed graph whose vertices are partitioned into those of Max, those of Min and random
vertices, every vertex having an outgoing edge; every random vertex has exactly two outgoing edges and moves along each with probability
$1/2$; and there are two terminal states $\mathrm{Win}$ and $\mathrm{Lose}$, each with a single outgoing edge, a loop. The value of a state is
the probability of reaching $\mathrm{Win}$ under a pair of optimal pure positional strategies (such a pair exists). The game is *stopping* if
for every initial state and every pair of pure positional strategies the play reaches $\mathrm{Win}$ or $\mathrm{Lose}$ with probability one.
The feasibility problem for semidefinite programs asks, given symmetric matrices $A_1, \dots, A_n, B \in \mathbb{Q}^{m \times m}$, whether
some $x \in \mathbb{R}^n$ satisfies

$$
x_1 A_1 + \dots + x_n A_n - B \succeq 0,
$$

that is, whether this matrix is positive semidefinite.

**Theorem.** There is a polynomial-time many-one reduction from the problem of deciding, given a stopping simple stochastic game and one of
its states $k$, whether the value of $k$ is at least $1/2$, to the feasibility problem for semidefinite programs.

The reduction goes through max-average constraint satisfaction: the value of $k$ is at least $1/2$ exactly when an associated system of
max-average constraints has a nonnegative rational solution, and max-average constraint satisfaction reduces in polynomial time to
semidefinite feasibility.

## Depends on

- [Stochastic arenas, stochastic reachability games and simple stochastic games](stochastic-arenas-and-games.md)
- [Polynomial-time many-one reducibility](../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Sources

- M. Bodirsky, G. Loho and M. Skomra, "Reducing Stochastic Games to Semidefinite Programming", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 145:1–145:15, doi:10.4230/LIPIcs.ICALP.2025.145: Section 2.1, Definition 1 (the feasibility problem for semidefinite programs); Section 2.2 (simple stochastic games, their values and stopping games); Proposition 5 (the max-average system); Corollary 10 (max-average constraint satisfaction reduces to semidefinite feasibility) and Corollary 11 (the reduction from stopping simple stochastic games); Figure 1 (its arcs are polynomial-time many-one reductions).
