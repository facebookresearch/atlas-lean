# Averaging the play probabilities of pure strategies

To analyze a randomized observation-based strategy in a POMDP, Chatterjee, Doyen, Gimbert and Henzinger separate the controller's randomness from the randomness of the state transitions. Their proof of Lemma 1 uses independent sequences in $[0,1]^\omega$ for these two roles. Fixing the first sequence $x$ gives a pure observation-based strategy $\sigma_x$; the transition probabilities themselves are not changed.

An expansion should construct these strategies, identify the probability law of the simulated play on finite-prefix cylinders, and establish the measurability needed to integrate over $x$. The target identity is equation (2) of the proof: for initial state $s_*$, Borel objective $E$ and randomized strategy $\sigma$, the average of $\Pr_{s_*}^{\sigma_x}(E)$ under product uniform measure is $\Pr_{s_*}^{\sigma}(E)$. Equations (3)–(5) identify the cylinder laws and use Fubini's theorem to separate the two sources of randomness.

## Depends on

- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Finite play prefixes](plays-strategies-and-winning/history.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Probability laws of plays](plays-strategies-and-winning/play-law-2.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, proof of Lemma 1, equations (2)–(5).
