# Hessian of a canonical-link generalized linear model

Let $(\Theta, b, \mu, V)$ be a
canonical cumulant specification: an open convex natural-parameter domain
$\Theta \subseteq \mathbb{R}$, a cumulant $b$ with $b' = \mu$ and $\mu' = V \ge 0$ on $\Theta$. For
a design $X$, offset $o$ and dispersion $\varphi > 0$, the Hessian matrix is
$-X^\top W(\beta)X/\varphi$, where $W(\beta)$ is the diagonal matrix of working weights
$V(\eta_i(\beta))$ and $\eta(\beta) = X\beta + o$. The companion result
`CanonicalCumulant.hasFDerivAt_glmScore` gives that on the coefficient domain it is the derivative
of the score.
