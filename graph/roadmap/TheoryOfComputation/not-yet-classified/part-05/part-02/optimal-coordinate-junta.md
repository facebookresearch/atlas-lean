# Optimal prediction from specified coordinates

Let $f$ be a sign function on uniform $n$-bit inputs and let $J$ be any set of observed
positions. The predictor that takes the sign of the conditional mean of $f$ given these
positions, with ties assigned $+1$, minimizes disagreement among all sign predictors using
only $J$. Its error is exactly half of one minus the mean absolute conditional mean. If $W$
is the sum of squared parity correlations on sets not contained in $J$, its error lies in
$[W/4,W/2]$. Both the empty and full observation sets are allowed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §9.6, final step of Theorem 9.28, p. 269; §3.4, Proposition 3.31, pp. 80–81, and §3.6, Exercise 3.34, p. 89. The source uses the upper estimate in junta approximation; the optimality formula and matching lower estimate are the finite projection calculation stated here.
