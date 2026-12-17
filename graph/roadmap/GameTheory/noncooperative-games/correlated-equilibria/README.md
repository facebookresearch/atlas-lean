# Correlated equilibria

A correlated equilibrium (Aumann 1974) is a probability distribution on strategy profiles such that, if a referee draws a profile from it and privately tells each player its own coordinate, no player gains by disobeying its recommendation. In a finite game the correlated equilibria are cut out of the simplex of distributions by finitely many linear inequalities, so they form a compact convex polytope. This polytope contains the Nash equilibria, which are exactly its product distributions (for Nash equilibria described by deviations to pure strategies), and is contained in the Hannan set of coarse correlated equilibria. Even simple games such as Chicken have correlated equilibria outside the convex hull of their Nash equilibria (Hart and Mas-Colell 2000, §2). Correlated equilibria are also what adaptive play reaches: the empirical distribution of play is a correlated approximate equilibrium exactly when every player's conditional regrets are small (Hart and Mas-Colell 2000).

- [Correlated equilibrium](is-correlated-eq.md)
- [Gain from a switched recommendation](switch-gain.md)
- [Correlated-equilibrium sums over a recommendation](sum-mul-switch-gain.md)
- [The set of correlated equilibria is convex](convex-set-of-is-correlated-eq.md)
- [The set of correlated equilibria is closed](is-closed-set-of-is-correlated-eq.md)
- [The set of correlated equilibria is compact](is-compact-set-of-is-correlated-eq.md)
- [Correlated equilibria are coarse correlated equilibria](is-coarse-correlated-eq.md)
- [A pure Nash equilibrium is a correlated equilibrium](is-correlated-eq-dirac.md)
- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Nash equilibria as product distributions

- [Product distribution of mixed strategies](product-dist.md)
- [The product distribution is a distribution](is-distribution-product-dist.md)
- [Weight of the opponents' profile](others-weight.md)
- [Expected cost of a pure strategy against mixed opponents](pure-cost.md)
- [Splitting the product weight](product-dist-eq-mul.md)
- [The opponents' weight ignores the own coordinate](others-weight-update.md)
- [Moving a recommendation event](sum-ite-update.md)
- [Expected cost under a product distribution](sum-product-dist-mul.md)
- [Correlated-equilibrium sums of a product distribution](sum-product-dist-mul-switch-gain.md)
- [Nash equilibria are correlated equilibria](is-correlated-eq-product-dist.md)
- [The product correlated equilibria are the Nash equilibria](is-correlated-eq-product-dist-iff.md)
- [Mixed Nash equilibria are correlated equilibria](is-correlated-eq-product-dist-of-is-mixe.md)

## Conditional regrets

- [Conditional regret](cond-regret.md)
- [Conditional regrets are linear in the empirical distribution](cond-regret-div-eq.md)
- [No conditional regret characterises correlated equilibria](is-correlated-eq-empirical-iff.md)
- [Regret-invariant mixed action](is-regret-invariant.md)
- [Blackwell's condition for regret-invariant play](sum-mul-sub-eq-zero-of-is-regret-invaria.md)

## Chicken

- [The game of Chicken](chicken-cost.md)
- [Aumann's correlated distribution for Chicken](chicken-ce.md)
- [Aumann's correlated equilibrium of Chicken](chicken-ce-is-correlated-eq.md)
- [Chicken's correlated equilibrium is not a product](chicken-ce-not-product.md)

## Bayesian rationality

Aumann (1987) derived correlated equilibrium from Bayesian decision theory: in a partition model with a common prior, where each player's action is part of the state of the world, if every player maximises expected payoff given its own information at every state, then the distribution of the action profile is a correlated equilibrium. Conversely, every correlated equilibrium arises in this way.

- [Correlated equilibrium as an expression of Bayesian rationality](is-correlated-eq-of-is-bayes-rational.md)
- [Every correlated equilibrium is the distribution of Bayes-rational play](is-bayes-rational-of-is-correlated-eq.md)
- [Correlated equilibria are exactly the distributions of Bayes-rational play](is-correlated-eq-iff-exists-is-bayes-rat.md)
- [Bayes rationality](is-bayes-rational.md)
- [Conditional expectation given a partition](cond-exp-cell.md)
- [Bayes rationality without normalisation](is-bayes-rational-iff-sum.md)

## A correlated equilibrium of Chicken outside the Nash hull

- [Correlated equilibria](chicken-ce-separates-mixed-nash.md)

## Coordination and learning: when is the deviation chosen?

In a mixed Nash profile each player draws independently. A mediator can instead draw one profile from a **joint distribution** $\mu$, then tell each player only its own recommended action. Hold the others obedient. Given a recommendation $r$ of positive probability, obeying must pay at least as much as switching to any $b$. Multiply this conditional comparison by the probability of hearing $r$ to get the [obedience inequalities](is-correlated-eq.md), one per player $i$ and ordered pair $r,b$:

$$
\sum_{a_{-i}} \mu(r,a_{-i})\bigl[u_i(r,a_{-i})-u_i(b,a_{-i})\bigr]\ge0.
$$

Here $\mu(r,a_{-i})$ means the mass of the profile with $i$'s coordinate set to $r$. If $r$ is never recommended, the inequality is $0\ge0$; there is no conditioning on an impossible event. These pairwise tests also rule out any rule that maps recommendations to actions: sum the test for each recommendation and its chosen replacement.

**Try Chicken.** Write each player's payoffs as a matrix with *own* actions Leave, Stay as rows and the other's in that order as columns: $\left(\begin{smallmatrix}5&3\\6&0\end{smallmatrix}\right)$. Sample uniformly from (Leave, Leave), (Leave, Stay), (Stay, Leave). Hearing Stay reveals Leave: obey for $6$ rather than $5$. Hearing Leave makes both opponent actions equally likely: obey for $(5+3)/2=4$ rather than $(6+0)/2=3$. The other player has the same tests. Is this independent mixing? Each stays with probability $1/3$, but both stay with probability zero, not $1/9$. The [Chicken separation result](chicken-ce-separates-mixed-nash.md) gives an even stronger witness: a linear score positive on this recommendation law and zero on each Nash outcome distribution. This is not merely a lottery over Nash outcomes. See Hart, *Adaptive Heuristics* (2005), §6, Figure 3, for [the distribution](chicken-ce.md).

**Learning from a record of play.** Let $a^1,\ldots,a^T$ be the actual joint actions in a finite game, $T>0$. Their empirical distribution $\hat\mu_T$ puts mass equal to relative frequency on each profile. External regret compares actual cumulative payoff to *always* playing a fixed action $b$ against the realized opponents. If for every $i,b$,

$$
\frac{1}{T}\sum_{t=1}^T\bigl[u_i(b,a^t_{-i})-u_i(a^t)\bigr]\le\varepsilon_T,
$$

then regrouping the sum by profile gives exactly the deviation inequality for an $\varepsilon_T$-[coarse correlated equilibrium](../no-regret-dynamics/is-coarse-correlated-eq-empirical.md). A coarse deviation commits **before** seeing one's recommendation; CE tests deviations **after** seeing it. If $\varepsilon_T\to0$, every limit point of empirical joint play is a CCE. Neither the empirical distribution itself nor the players' current strategies need converge to a single Nash profile.

*Counterexample to upgrading CCE to CE.* Column is indifferent everywhere. Its three columns are Left, Middle, Right. Row's three possible actions pay $(1,0,0)$, $(2,1,0)$, and $(0,0,1)$, respectively, across those columns. Cycle through the three diagonal cells equally often. Row averages $1$ and can earn only $1/3,1,1/3$ from the three fixed actions; column cannot gain. But on the first recommendation, switching from the first row to the second gains $1$. The empirical limit is coarse correlated, not correlated. The individual actions keep cycling. In the venue capstone the fair public coin puts positive weight on both pure Nash cells, yet the *product* of its two fair marginals is not Nash.

Reading: Osborne and Rubinstein (1994), §3.3; Roughgarden, [No-Regret Dynamics, §3](https://theory.stanford.edu/~tim/f13/l/l17.pdf).

- [Correlated equilibria of succinct games of polynomial type are computable in polynomial time](papadimitriou-roughgarden-ce-in-succinct-games.md)
- [Kakade–Kearns–Langford–Ortiz: correlated equilibria of graphical games as local Markov networks](correlated-equilibria-in-graphical-games.md)
- [von Stengel–Forges: extensive-form correlated equilibrium](extensive-form-correlated-equilibrium.md)

## Related topics

- [Nash's theorem](../nash-s-theorem/README.md): mixed Nash equilibria, the product correlated equilibria.
- [No-regret dynamics](../no-regret-dynamics/README.md): coarse correlated equilibria (the Hannan set), which contain the correlated equilibria, and the unconditional regrets that lead to them.
- [Adaptive heuristics](../adaptive-heuristics/README.md): regret matching, whose empirical play converges to the set of correlated equilibria.
- [Blackwell approachability](../blackwell-approachability/README.md): the tool that makes conditional regrets vanish.
- [Linear programming](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/README.md): the correlated equilibria are the feasible set of a linear program, and linear duality proves that it is nonempty (Hart and Schmeidler 1989).
- [Revelation principle](../../mechanism-design/revelation-principle/README.md): the reduction to direct, obeyed recommendations is the revelation argument for mechanisms with private information.
- [Common knowledge and the agreement theorem](../common-knowledge-and-the-agreement-theorem/README.md): the partition model with a common prior that underlies Aumann's Bayesian view of correlated equilibrium.

- [Cyclic gain](cyclic-gain.md)

- [Cyclic max gain](cyclic-max-gain.md)

- [Diagonal Law](diagonal-law.md)

- [Diagonal Law expectation](diagonal-law-expectation.md)

- [Diagonal Play](diagonal-play.md)

- [Expected fixed](expected-fixed.md)

- [Expected follow](expected-follow.md)

- [Expected shift](expected-shift.md)

- [Expected single switch](expected-single-switch.md)

- [Game Cost](game-cost.md)

- [Is Coarse Correlated Eq diagonal Law](is-coarse-correlated-eq-diagonal-law.md)

- [Not is Correlated Eq diagonal Law](not-is-correlated-eq-diagonal-law.md)

- [Row Payoff](row-payoff.md)
