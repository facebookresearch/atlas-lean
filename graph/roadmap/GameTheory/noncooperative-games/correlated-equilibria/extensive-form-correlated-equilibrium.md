# von Stengel–Forges: extensive-form correlated equilibrium

In two-player extensive games with perfect recall and no chance moves, the extensive-form correlated equilibria form a polytope with a polynomial-size linear description, so one maximizing the payoff sum is found in polynomial time; with chance moves (or a third player), and for strategic-form correlated equilibria, maximizing the payoff sum is NP-hard.

**Theorem (von Stengel and Forges, 2008).** Let $\Gamma$ be a finite extensive game with perfect recall, given by its game tree, information sets, moves, chance probabilities and rational payoffs; sizes and running times are measured in the size of this description. A pure strategy of player $i$ chooses a move $c \in C_h$ at every information set $h \in H_i$ of $i$, and a *correlation device* is a probability distribution $\mu$ on strategy profiles. For a device $\mu$, consider the extended game in which a chance move first selects a profile according to $\mu$ and, whenever player $i$ reaches an information set $h \in H_i$, player $i$ privately receives as a signal the move at $h$ prescribed by the selected profile. An *extensive-form correlated equilibrium* (EFCE) is a device $\mu$ for which following all recommendations is a Nash equilibrium of this extended game (Definition 2.2). Thus a recommendation is revealed only when its information set is reached, and a player who considers deviating at $h$ may choose any moves at all of his later information sets, using the signals received so far. Restricting $\mu$ to reduced strategy profiles loses no generality (Section 2.2). Let MAXPAY-EFCE, MAXPAY-CE, MAXPAY-AFCE and MAXPAY-NE denote the problems of finding an EFCE, a correlated equilibrium of the strategic form, an agent-form correlated equilibrium, and a Nash equilibrium, respectively, with maximum sum of the players' expected payoffs. Then:

1. (Theorem 1.1.) For two-player extensive games with perfect recall and without chance moves, the set of EFCE is described by a system of linear equations and inequalities of size polynomial in the game tree (in variables for pairs of sequences of the two players), and from any solution a pair of reduced pure strategies with the corresponding recommendations can be sampled in polynomial time. Consequently MAXPAY-EFCE is solvable in polynomial time for these games.
2. (Theorem 1.2.) For two-player extensive games with perfect recall and without chance moves, MAXPAY-CE is NP-hard.
3. (Theorem 1.3.) For two-player extensive games with perfect recall and with chance moves, MAXPAY-NE, MAXPAY-CE, MAXPAY-AFCE and MAXPAY-EFCE are all NP-hard. The same reduction gives NP-hardness for games with three players and no chance moves, the chance move being replaced by a move of a third player whose payoff is the negative of the common payoff of the other two (Section 3.7).

## Expansion

The positive result uses the sequence form of the two-player game. A *correlation plan* assigns a probability to each relevant pair of sequences of the two players; Theorem 3.9 shows that the correlation plans satisfying certain linear consistency constraints are exactly the marginals of distributions on reduced strategy pairs, and that a reduced strategy pair can be sampled from such a plan by recommending moves information set by information set, each conditioned on what has been recommended to the other player. The EFCE incentive constraints (13)–(15) are linear in the correlation plan: they compare, at each information set and for each recommended move, the value of following recommendations with the value of an optimal deviation continuation, computed by auxiliary variables over the subsequent information sets. All these constraints have polynomial size in the game tree.

The hardness results are reductions from SAT. In the game built from a formula in conjunctive normal form with $m$ variables and $n$ clauses, an initial chance move picks one of $n$ clause nodes of player 2 with probability $1/n$, player 1 has one information set per variable, and both players receive identical payoffs; there is a pure strategy profile, which is a Nash equilibrium, giving each player payoff $1$ if the formula is satisfiable, and every profile gives at most $1 - 1/n$ otherwise. Since all four equilibrium notions are convex combinations of pure profiles, maximizing the payoff sum decides satisfiability. Replacing the chance move by a move of player 2 yields Theorem 1.2 for strategic-form correlated equilibria.

Key unstated prerequisites needed before this node is ready for formalization:

- Extensive games with perfect recall, information sets, reduced strategies and the sequence form.
- Correlation devices, the extended game with private move recommendations, and its Nash equilibria.
- The characterization of correlation plans by linear constraints for two-player games without chance moves (Theorem 3.9) and the EFCE incentive constraints.
- The SAT reductions of Section 3.7.

## Depends on

- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Proof depends on

- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Sources

- Bernhard von Stengel and Françoise Forges, "Extensive-form correlated equilibrium: definition and computational complexity", *Mathematics of Operations Research* 33(4), 2008, 1002–1022, [https://doi.org/10.1287/moor.1080.0340](https://doi.org/10.1287/moor.1080.0340) (Definitions 2.1 and 2.2; Section 2.2; Theorems 1.1, 1.2 and 1.3; Theorem 3.9 and the incentive constraints (13)–(15); Section 3.7 for the hardness proofs and the three-player variant).
