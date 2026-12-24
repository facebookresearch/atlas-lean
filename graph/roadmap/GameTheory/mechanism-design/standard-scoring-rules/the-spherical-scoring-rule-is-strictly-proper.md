# The spherical scoring rule is strictly proper

On a finite outcome set, the spherical scoring rule $S(p, \omega) = p(\omega) / \|p\|_2$ is strictly proper on the whole probability simplex.

## Proof sketch

The expected score is $\langle q, p\rangle / \|p\|$, which by Cauchy–Schwarz is at most $\|q\|$ with equality iff $p$ is a positive multiple of $q$, i.e. $p = q$ on the simplex.

## Depends on

- [Characterization of strictly proper real-valued scoring rules](../proper-scoring-rules/is-strictly-proper-iff-exists-strict-con.md)
- [Scoring Rule](../proper-scoring-rules-quadratic-logarithmic-and-l/scoring-rule.md)
- [Is Strictly Proper](../proper-scoring-rules-quadratic-logarithmic-and-l/is-strictly-proper.md)

## Sources

- Tilmann Gneiting and Adrian E. Raftery, "Strictly Proper Scoring Rules, Prediction, and Estimation", Journal of the American Statistical Association, 2007.
