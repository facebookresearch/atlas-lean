# The quadratic (Brier) scoring rule is strictly proper

Let $p$ be a reported probability vector and $q$ a belief on a finite outcome set $\Omega$. The quadratic scoring rule $S(p, \omega) = 2 p(\omega) - \sum_{\omega'} p(\omega')^2$ and the Brier score $-\sum_{\omega'} (p(\omega') - \mathbf 1[\omega' = \omega])^2$ are [strictly proper](../remaining-clauses-of-scoring-rules-and-properness.md) for all reports and beliefs on the whole probability simplex, with quadratic scores in $[-1, 1]$; any positive affine transformation $a + bS$ with $b > 0$ is strictly proper with values in $[a - b, a + b]$.

See also the [expected Brier regret identity](brier-loss-regret.md) and the [characterization of proper scoring rules](../characterization-of-proper-scoring-rules.md).

## Sources

- Eric Friedman, Paul Resnick and Rahul Sami, "Manipulation-Resistant Reputation Systems", Algorithmic Game Theory, Cambridge University Press, 2007.
- Glenn W. Brier, "Verification of Forecasts Expressed in Terms of Probability", Monthly Weather Review, 1950.
- Tilmann Gneiting and Adrian E. Raftery, "Strictly Proper Scoring Rules, Prediction, and Estimation", Journal of the American Statistical Association, 2007.
