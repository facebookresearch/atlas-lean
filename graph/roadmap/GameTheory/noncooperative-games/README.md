# Noncooperative games

Noncooperative game theory studies strategic games in which each player chooses a strategy to optimise its own payoff or cost: Nash equilibria and the minimax theorem, evolutionarily stable strategies, potential and congestion games, routing games with Wardrop equilibria, the price of anarchy and of stability, learning dynamics such as no-regret play, regret matching and Blackwell approachability together with correlated and coarse correlated equilibria, and mean field games with a continuum of players.

Every finite game has a mixed equilibrium ([Nash's theorem](nash-s-theorem/README.md), proved from Brouwer's fixed-point theorem); in two-player zero-sum games this is [von Neumann's minimax theorem](von-neumann-s-minimax-theorem/README.md). For two players the [Lemke–Howson algorithm](bimatrix-games-and-the-lemke-howson-algorithm/README.md) finds an equilibrium by following a path, which shows that nondegenerate bimatrix games have an odd number of equilibria; abstracting this argument gives the complexity class [PPAD](../../TheoryOfComputation/completeness-other-classes/ppad-and-the-end-of-the-line-problem/README.md), for which computing approximate Nash equilibria is complete. [Potential games](potential-games/README.md), which include all congestion games by Rosenthal's theorem, even have pure equilibria, reached by best-response dynamics, and in fair cost-sharing network design some equilibrium costs at most $H(k)$ times the optimum. Algorithmic game theory then asks how much selfish behaviour costs, through the price of anarchy that Koutsoupias and Papadimitriou introduced for [selfish load balancing](selfish-load-balancing/README.md), where pure equilibria on $m$ identical machines cost at most $2 - 2/(m+1)$ times the optimum: in [nonatomic routing](selfish-routing-and-the-price-of-anarchy/README.md) Wardrop equilibria exist, have a unique cost and cost at most $4/3$ of the optimum for affine latencies, while [atomic congestion games with affine delays](atomic-congestion-games-with-affine-delays/README.md) have price of anarchy $5/2$. Roughgarden's smoothness arguments make such bounds hold for the outcomes of [no-regret dynamics](no-regret-dynamics/README.md) as well. Learning in repeated games leads to correlated rather than Nash equilibria: [correlated equilibria](correlated-equilibria/README.md) form a polytope containing the Nash equilibria, simple [adaptive heuristics](adaptive-heuristics/README.md) such as regret matching make the empirical distribution of play converge to it, and their analysis rests on [Blackwell approachability](blackwell-approachability/README.md) for games with vector payoffs; uncoupled dynamics, by contrast, cannot guarantee convergence to Nash equilibrium. Aumann showed that correlated equilibrium is also what Bayesian rationality predicts: in a partition model with a common prior, players who maximise expected payoff given their own information play a correlated equilibrium. In the [same model](common-knowledge-and-the-agreement-theorem/README.md), agents whose posteriors for an event are common knowledge cannot agree to disagree. With a continuum of identical players, Lasry and Lions' [mean field games](mean-field-games/README.md) replace the opponents by their distribution; crowd aversion (monotonicity) makes the equilibrium unique, by the argument that gives Wardrop equilibria unique latencies.

- [Nash's theorem](nash-s-theorem/README.md)
- [Infinite, discontinuous and supermodular games](infinite-discontinuous-and-supermodular-games/README.md)
- [Von Neumann's minimax theorem](von-neumann-s-minimax-theorem/README.md)
- [Weighted congestion games](weighted-congestion-games/README.md)
- [Bimatrix games and the Lemke–Howson algorithm](bimatrix-games-and-the-lemke-howson-algorithm/README.md)
- [Potential games](potential-games/README.md)
- [Potential games in strategic form](potential-games-in-strategic-form/README.md)
- [Selfish load balancing](selfish-load-balancing/README.md)
- [Selfish routing and the price of anarchy](selfish-routing-and-the-price-of-anarchy/README.md)
- [Singleton congestion games](singleton-congestion-games/README.md)
- [Stackelberg commitment](stackelberg-commitment/README.md)
- [Support enumeration](support-enumeration/README.md)
- [Verification of Nash equilibria](verification-of-nash-equilibria/README.md)
- [Atomic congestion games with affine delays](atomic-congestion-games-with-affine-delays/README.md)
- [Best responses to the history of play](best-responses-to-the-history-of-play/README.md)
- [No-regret dynamics](no-regret-dynamics/README.md)
- [Price of anarchy](price-of-anarchy/README.md)
- [Regret and empirical equilibria](regret-and-empirical-equilibria/README.md)
- [Regrets and cycling in matrix games](regrets-and-cycling-in-matrix-games/README.md)
- [Payoff computations for perfect-information trees](payoff-computations-for-perfect-information-tree/README.md)
- [Population contests](population-contests/README.md)
- [Correlated equilibria](correlated-equilibria/README.md)
- [Empirical joint laws of repeated play](empirical-joint-laws-of-repeated-play/README.md)
- [Evolutionarily stable strategies in asymmetric games](evolutionarily-stable-strategies-in-asymmetric-g/README.md)
- [Evolutionary dynamics and revision protocols](evolutionary-dynamics-and-revision-protocols/README.md)
- [Common knowledge and the agreement theorem](common-knowledge-and-the-agreement-theorem/README.md)
- [Bayesian type spaces and global games](bayesian-type-spaces-and-global-games/README.md)
- [Blackwell approachability](blackwell-approachability/README.md)
- [Adaptive heuristics](adaptive-heuristics/README.md)
- [Mean field games](mean-field-games/README.md)
- [Mixed equilibrium support condition](mixed-equilibrium-support-condition/README.md)
- [Extensive-form, repeated and Bayesian games](extensive-form-repeated-and-bayesian-games/README.md)
- [Equilibrium refinements and purification](equilibrium-refinements-and-purification/README.md)
- [Feasible and individually rational payoffs](feasible-and-individually-rational-payoffs/README.md)
- [Imperfect public monitoring folk theorem](imperfect-public-monitoring-folk-theorem/README.md)
- [Best-response (support) condition](best-response-condition.md)
- [Explicit and succinct game representations](explicit-and-succinct-game-representations/README.md)
- [Equilibrium search problems](equilibrium-search-problems.md)
- [Equilibrium search is total and polynomially verifiable](equilibrium-search-is-total-and-polynomially-verifiable.md)
- [Polynomial-time verification of (approximate) equilibria](polynomial-time-verification-of-equilibria.md)
- [Optimal mixed strategy to commit to (two-player normal form)](optimal-mixed-strategy-to-commit-to.md)
- [Commitment is worth at least any Nash equilibrium](commitment-is-worth-at-least-any-nash-equilibrium.md)
- [Simultaneous-move games: a semester course](simultaneous-move-games-course/README.md)

## Related topics

- [Cooperative game theory](../cooperative-games/README.md): games with binding agreements, the core and the Shapley value.
- [Linear programming](../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/README.md): LP duality, equivalent to the minimax theorem and behind the Bondareva–Shapley theorem.
- [Online learning and boosting](../../ComputerScience/machine-learning/online-learning-and-boosting/README.md): Hedge and weighted majority, the no-regret algorithms used in repeated games.
- [Matchings and flows](../../GraphTheory/matchings-and-flows/README.md): network flows, the combinatorial model behind routing games.
- [Mechanism design](../mechanism-design/README.md): designing the game so that its equilibria, in dominant strategies or Bayesian Nash, achieve a given outcome.

## Research directions

- [Smallest error of polynomial-time approximate Nash equilibria of bimatrix games (open problem)](smallest-error-of-polynomial-time-approximate-nash-equilibria.md)
- [Optimal rate of sequential calibration](optimal-rate-of-sequential-calibration.md)

- [Maximum number of Nash equilibria in bimatrix games](maximum-number-of-nash-equilibria-in-bimatrix-games.md)

## Explicit encodings of finite games with rational payoffs

- [Explicit finite game with rational payoffs](explicit-game.md)
- [Strategy](strategy.md)
- [Profile](profile.md)
- [Binary size of a rational number](rat-bit-length.md)
- [Header size of an explicit game](header-bit-length.md)
- [Payoff-table size of an explicit game](table-bit-length.md)
- [Size of an explicit game](size.md)
- [Rat Bit Length zero](rat-bit-length-zero.md)
- [Rat Bit Length neg](rat-bit-length-neg.md)
- [Two le rat Bit Length](two-le-rat-bit-length.md)
- [Card profile](card-profile.md)
- [Two mul card le table Bit Length](two-mul-card-le-table-bit-length.md)
- [Realization of an explicit game](to-strategic-game.md)
- [To Strategic Game payoff](to-strategic-game-payoff.md)
- [Explicit bimatrix game with rational payoffs](explicit-bimatrix.md)
- [View an explicit bimatrix game as a two-player explicit game:](to-explicit-game.md)
- [To Explicit Game payoff zero](to-explicit-game-payoff-zero.md)
- [To Explicit Game payoff one](to-explicit-game-payoff-one.md)
- [Size of an explicit bimatrix game](size-2.md)
- [Size eq](size-eq.md)
- [Real Row Payoff](real-row-payoff.md)
- [Real Col Payoff](real-col-payoff.md)

## Finite-game payoff computations

- [Expected payoff at a pure profile](expected-payoff-single.md)

## Exact potentials and unilateral profile comparisons

- [Exactness on unilateral pairs](is-exact-potential-iff-forall-eq-off.md)
