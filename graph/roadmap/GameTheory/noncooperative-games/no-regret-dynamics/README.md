# No-regret dynamics

When a game is played repeatedly and every player uses a no-regret learning algorithm, the empirical distribution of play converges to the set of coarse correlated equilibria. Roughgarden's smoothness framework shows that price-of-anarchy bounds proved by a smoothness argument hold for these outcomes too, so the time-averaged social cost of no-regret play is nearly as good as that of any Nash equilibrium. A simple strategy with vanishing regret is unconditional regret matching, which plays each action with probability proportional to the positive part of its average regret; it is Blackwell's approachability strategy for the nonpositive orthant of regret vectors (Hart and Mas-Colell 2000, Theorem B). External and swap regret, the Blum–Mansour reduction of swap regret to external regret with its bound, and the losses a game induces for each player's regret are grouped here as well.

- [Distribution on strategy profiles](is-distribution.md)
- [Coarse correlated equilibrium](is-coarse-correlated-eq.md)
- [Empirical distribution of play](empirical.md)
- [Expectations under the empirical distribution](sum-empirical-mul.md)
- [The empirical distribution is a distribution](is-distribution-empirical.md)
- [Regret against a fixed strategy](regret.md)
- [No-regret dynamics converge to coarse correlated equilibria](is-coarse-correlated-eq-empirical.md)
- [Social cost](social-cost.md)
- [Smooth game](is-smooth.md)
- [Extension theorem for coarse correlated equilibria](expected-social-cost-le.md)
- [Robust price of anarchy for no-regret dynamics](average-social-cost-le.md)
- [No-swap-regret dynamics converge to correlated equilibria](no-swap-regret-dynamics-converge-to-correlated-equilibria.md)
- [Learning Dynamics in Games](learning-dynamics-in-games/README.md)

## Unconditional regret matching

- [Regret vector](regret-vector.md)
- [Unconditional regret matching](urm.md)
- [Regret-matching probabilities are nonnegative](urm-nonneg.md)
- [Regret-matching probabilities add up to one](sum-urm.md)
- [Coordinates of the expected regret vector](mixed-payoff-regret-vector-apply.md)
- [Nonpositive orthant](orthant.md)
- [Positive part of a vector](pos-part.md)
- [Negative part of a vector](neg-part.md)
- [A vector minus its negative part](sub-neg-part.md)
- [Positive and negative parts are orthogonal](inner-pos-part-neg-part.md)
- [Distance to the nonpositive orthant](norm-pos-part-eq-inf-dist.md)
- [Norm of the negative part](norm-neg-part-le.md)
- [Regret matching meets Blackwell's condition with equality](inner-pos-part-mixed-payoff-urm.md)
- [Unconditional regret matching has vanishing expected regret](average-regret-le-of-urm.md)

## Subtopics

- [External and swap regret](external-and-swap-regret/README.md)
- [Blum-Mansour swap-regret decomposition](blum-mansour-swap-regret-decomposition/README.md)
- [Blum-Mansour swap-regret bound](blum-mansour-swap-regret-bound/README.md)
- [Induced losses for regret in games](induced-losses-for-regret-in-games/README.md)

## Hedge dynamics in a finite game

- [Initial Hedge weight](game-dynamics-weight-zero.md)
- [Probability in a Hedge round](game-dynamics-probability.md)
- [Hedge weight after one more round](game-dynamics-weight-succ.md)

## The normalized exponential (Hedge) step and the replicator equation

- [Exponential fitness step](exp-step.md)
- [Closed form](exp-step-apply.md)
- [Positive normalizer](sum-mul-exp-pos.md)
- [Simplex invariance](exp-step-mem-simplex.md)
- [Support invariance](exp-step-eq-zero-iff.md)
- [Relative interior invariance](exp-step-pos-iff.md)
- [Zero step](exp-step-zero.md)
- [Equal fitness](exp-step-of-fitness-eq.md)
- [Derivative at zero](has-deriv-at-exp-step.md)
- [Derivative under the scaling `η = c h`](has-deriv-at-exp-step-mul.md)
- [Derivative at zero, vector form](has-deriv-at-exp-step-pi.md)
- [Bridge to the replicator equation](has-deriv-at-exp-step-of-is-solution.md)
- [Bridge to the replicator equation at every time](has-deriv-at-exp-step-of-is-solution-of.md)
- [Semigroup for constant fitness](exp-step-add-of-const.md)
- [Constant fitness: the steps are the exact flow](is-solution-exp-step-of-const.md)
- [Local defect of the exponential step, one coordinate](abs-exp-step-sub-sub-field-le.md)
- [Local defect of the exponential step](norm-exp-step-sub-sub-smul-field-le.md)
- [Finite-horizon error of the exponential step](exp-step-finite-horizon-error-le.md)
- [Convergence on a finite horizon](exp-step-finite-horizon-tendsto.md)
- [Finite-horizon error from bounded fitness](exp-step-finite-horizon-error-le-of-boun.md)
- [Convergence on a finite horizon from bounded fitness](exp-step-finite-horizon-tendsto-of-bound.md)
- [Fitness of the counterexample game](fitness.md)
- [The uniform state](half-2.md)
- [The uniform state lies in the simplex](half-mem.md)
- [The fitness of this game is continuous](continuous-fitness.md)
- [Field, first coordinate](field-zero.md)
- [Field, second coordinate](field-one.md)
- [Lipschitz field](lipschitz-on-with-field.md)
- [First coordinate of a step](exp-step-apply-zero.md)
- [One step from the uniform state](exp-step-half.md)
- [Semigroup violation](exp-step-exp-step-ne.md)
- [The step maps are not the flow maps](not-exists-solution-eq-exp-step.md)
- [One step is behind the exact solution](two-thirds-lt-of-is-solution.md)
- [A solution that the step misses](exists-is-solution-ne-exp-step.md)

## The exponential fitness step as an exponential reweighting

- [Normalized Hedge is exponential reweighting by minus the scaled loss](hedge-div-total-eq-exp-weight.md)
- [The exponential fitness step is exponential reweighting by the scaled fitness](exp-step-eq-exp-weight.md)

## Optimistic multiplicative weights: equalizing fixed points

- [Row Loss](row-loss.md)
- [Col Gain](col-gain.md)
- [Row Loss eq mul Vec](row-loss-eq-mul-vec.md)
- [Col Gain eq vec Mul](col-gain-eq-vec-mul.md)
- [Exp Weight](exp-weight.md)
- [Omwu Step](omwu-step.md)
- [Omwu Pairs](omwu-pairs.md)
- [Omwu](omwu.md)
- [Duality Gap](duality-gap.md)
- [Omwu one](omwu-one.md)
- [The optimistic recursion](omwu-succ-succ.md)
- [The duality gap of mixed strategies is nonnegative](duality-gap-nonneg.md)
- [Exp Weight const](exp-weight-const.md)
- [Equalizing](equalizing.md)
- [Equalizing profiles are fixed by OMWU](omwu-of-equalizing.md)
- [Unilateral deviations from an equalizing profile keep the value](deviation-eq.md)
- [Duality Gap of equalizing](duality-gap-of-equalizing.md)
- [Duality gap `0` at every time](duality-gap-omwu-of-equalizing.md)
- [Const of exp Weight eq](const-of-exp-weight-eq.md)
- [Interior one-step fixed points are equalizing](equalizing-of-omwu-step-eq.md)
- [Interior one-step fixed points have duality gap `0`](duality-gap-eq-zero-of-omwu-step-eq.md)
- [Pennies](pennies.md)
- [Half](half.md)
- [Matching pennies from uniform play](pennies-uniform.md)
- [Two Thirds](two-thirds.md)
- [Not every start is fixed](pennies-moves-row.md)
- [The column player moves the other way](pennies-moves-col.md)
- [Duality Gap pennies half two Thirds](duality-gap-pennies-half-two-thirds.md)
- [Dagan–Daskalakis–Fishelson–Golowich and Peng–Rubinstein: distributional swap regret with polylogarithmic dependence on the number of actions](swap-regret-with-polylog-dependence-on-actions.md)
- [Hart–Mansour: uncoupled Nash equilibrium procedures need exponential communication](hart-mansour-communication-of-uncoupled-dynamics.md)
- [Mertikopoulos–Papadimitriou–Piliouras: follow-the-regularized-leader is Poincaré recurrent in zero-sum games](poincare-recurrence-of-regularized-learning.md)
- [Even-Dar–Mansour–Nadav: no-regret play in socially concave games approaches Nash equilibrium](even-dar-mansour-nadav-socially-concave-games.md)

## Related topics

- [Hedge algorithm](../../../ComputerScience/machine-learning/online-learning-and-boosting/hedge-algorithm/README.md): a no-regret algorithm with its loss bounds.
- [Potential games](../potential-games/README.md): pure Nash equilibria and best-response dynamics, the equilibria that no-regret outcomes generalise.
- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/README.md): in two-player zero-sum games, no-regret play approaches the value of the game.
- [Atomic congestion games with affine delays](../atomic-congestion-games-with-affine-delays/README.md): a smooth class of games, with robust price of anarchy $5/2$.
- [Correlated equilibria](../correlated-equilibria/README.md): the conditional version, reached when conditional regrets vanish; correlated equilibria are coarse correlated equilibria.
- [Blackwell approachability](../blackwell-approachability/README.md): the vector-payoff theorem behind regret-based strategies.
