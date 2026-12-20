# Adaptive heuristics

Adaptive heuristics are simple, myopic rules of behaviour for repeated games that move play in seemingly better directions (Hart 2005). The leading example is regret matching (Hart and Mas-Colell 2000): a player switches from its last action to another with probability proportional to its regret for not having made that switch in the past. When every player uses it, the empirical distribution of play converges almost surely to the set of correlated equilibria. Such dynamics are uncoupled, since each player uses only its own payoffs, and uncoupled dynamics cannot guarantee convergence to Nash equilibrium (Hart and Mas-Colell 2003). Calibrated forecasting (Foster and Vohra 1998) is a related route to correlated equilibria, built on the same regret-invariance condition.

- [Last-Iterate Convergence in Monotone Games](last-iterate-convergence-in-monotone-games/README.md)
- [Optimistic Learning Dynamics and Polylogarithmic Regret in Games](optimistic-learning-dynamics-in-games/README.md)

## Regret matching

- [Regret matching](regret-matching.md)
- [Regret matching leads to correlated equilibria](regret-matching-tendsto-correlated-eq.md)

## Uncoupled dynamics

- [Nash equilibrium of Jordan's games](jordan-eq.md)
- [Uncoupled dynamics do not lead to Nash equilibrium](not-exists-uncoupled-stable-dynamic.md)

## Calibrated forecasting

- [Calibration score](calibration-score.md)
- [Asymptotic calibration](exists-calibrated-forecast.md)

## Regret matching on the cyclic three-action game

- [Abs game Cost le](abs-game-cost-le.md)
- [Game Cost mu bound](game-cost-mu-bound.md)
- [Every external regret of player `0` is `0`](regret-diagonal-play.md)
- [Cond Regret diagonal Play two zero](cond-regret-diagonal-play-two-zero.md)
- [Cond Regret diagonal Play two one](cond-regret-diagonal-play-two-one.md)
- [A worked regret-matching transition](regret-matching-diagonal-play.md)
- [Unconditional regret matching falls back to uniform](urm-diagonal-play.md)

## Regret matching: the rule as a mixed action, inertia, and non-vacuity

- [The regret-matching weights add up to `1`](sum-regret-matching.md)
- [No positive regret: repeat](regret-matching-of-nonpos.md)
- [Switch Gain le](switch-gain-le.md)
- [Footnote 5 of Hart and Mas-Colell](regret-matching-nonneg.md)
- [Footnote 5 gives positive inertia](regret-matching-last-pos.md)
- [External regret is the sum of conditional regrets](regret-eq-sum-cond-regret.md)
- [Cond Regret self](cond-regret-self.md)
- [With two actions, external and conditional regret coincide](regret-eq-cond-regret-of-card-eq-two.md)
- [Regret nonpos of cond Regret nonpos](regret-nonpos-of-cond-regret-nonpos.md)
- [Correlated equilibria exist](nonempty-set-of-is-correlated-eq.md)
- [Regret matching, with witnesses](regret-matching-eventually-near-correlat.md)

## Shapley's counterexample: discrete fictitious play need not approach equilibrium

- [Outcome](outcome.md)
- [Outcome](outcome-2.md)
- [Row Util](row-util.md)
- [Col Util](col-util.md)
- [Row Pay](row-pay.md)
- [Col Pay](col-pay.md)
- [Row Pay R](row-pay-r.md)
- [Col Pay R](col-pay-r.md)
- [Not constant Sum](not-constant-sum.md)
- [Outcome ne C iff](outcome-ne-c-iff.md)
- [Row Score](row-score.md)
- [Col Score](col-score.md)
- [Bump](bump.md)
- [Counts](counts.md)
- [Simultaneous discrete fictitious play](is-fictitious-play.md)
- [Phase Invariant](phase-invariant.md)
- [Cycle Invariant](cycle-invariant.md)
- [Cycle Invariant bump and pay Sum eq three](cycle-invariant-bump-and-pay-sum-eq-thre.md)
- [Lyapunov bound](cycle-invariant-counts-and-best-score-su.md)
- [Pay sum eq three](pay-sum-eq-three.md)
- [Outcome ne C](outcome-ne-c.md)
- [Row Sel](row-sel.md)
- [Col Sel](col-sel.md)
- [Fp Play](fp-play.md)
- [Fp State](fp-state.md)
- [Fp Row](fp-row.md)
- [Fp Col](fp-col.md)
- [Empirical](empirical.md)
- [Uniform](uniform.md)
- [Distance from the equilibrium](one-sixth-lt-dist.md)
- [Row Val](row-val.md)
- [Col Val](col-val.md)
- [Uniform of complementary](uniform-of-complementary.md)
- [Complementary of le](complementary-of-le.md)
- [Uniform S](uniform-s.md)
- [Is Bimatrix Nash iff](is-bimatrix-nash-iff.md)
- [Nash Set](nash-set.md)
- [Distance from the Nash set](one-sixth-lt-inf-dist-nash-set.md)
- [Not tendsto inf Dist nash Set](not-tendsto-inf-dist-nash-set.md)
- [Complementary of tendsto row](complementary-of-tendsto-row.md)
- [Complementary of tendsto col](complementary-of-tendsto-col.md)
- [No limit](not-tendsto-empirical.md)
- [Product Empirical](product-empirical.md)
- [One eighteenth lt dist product](one-eighteenth-lt-dist-product.md)
- [Joint Count](joint-count.md)
- [Joint Count eq zero of outcome eq C](joint-count-eq-zero-of-outcome-eq-c.md)
- [Uniform mul uniform](uniform-mul-uniform.md)

## The RVU property of optimistic follow the regularized leader and optimistic Hedge

- [Online learning algorithm on the simplex](simplex-algorithm.md)
- [The RVU property](has-rvuproperty.md)

## Higher-order smoothness of Optimistic Hedge in games

- [Joint strategy and loss recursion for Optimistic Hedge](optimistic-hedge-run.md)

## Last-iterate convergence of optimistic multiplicative weights

- [Last-iterate convergence for optimistic Hedge with zero previous loss](optimistic-hedge-tendsto-of-unique.md)

## Related topics

- [Correlated equilibria](../correlated-equilibria/README.md): the limit of regret matching, characterised by vanishing conditional regrets.
- [Blackwell approachability](../blackwell-approachability/README.md): the theory behind regret-based strategies.
- [No-regret dynamics](../no-regret-dynamics/README.md): unconditional regrets, Hannan consistency and coarse correlated equilibria.
- [Hedge algorithm](../../../ComputerScience/machine-learning/online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/README.md): a Hannan-consistent (no external regret) algorithm, an alternative to unconditional regret matching.
- [Nash's theorem](../nash-s-theorem/README.md): the equilibria that uncoupled dynamics cannot guarantee to reach.
