# The iteratively reweighted least-squares step solves the Fisher-scoring equations

For a
design $X$, responses $y$, a mean function $\mu$ and a weight function $V$, write $\eta = X\beta$,
$W(\beta) = \operatorname{diag}(V(\eta_i))$, the working response
$z_i = \eta_i + (y_i - \mu(\eta_i))/V(\eta_i)$, and let the IRLS step be the closed-form weighted
least-squares candidate for $z$ on $X$ with weights $V(\eta_i)$. If the weights at $\beta$ are
nonzero and $X^\top W(\beta)X$ is invertible, the IRLS step $T$ satisfies
$X^\top W(\beta)X\,(T(\beta) - \beta) = X^\top(y - \mu(X\beta))$.
