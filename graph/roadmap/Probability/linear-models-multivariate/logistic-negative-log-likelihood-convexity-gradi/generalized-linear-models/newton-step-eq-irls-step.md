# Newton–Raphson is iteratively reweighted least squares

For a design $X$, responses $y$, a
mean function $\mu$ and a weight function $V$, write $\eta = X\beta$,
$W(\beta) = \operatorname{diag}(V(\eta_i))$, the working response
$z_i = \eta_i + (y_i - \mu(\eta_i))/V(\eta_i)$, and let the IRLS step be the closed-form weighted
least-squares candidate $(X^\top W(\beta)X)^{-1}X^\top W(\beta)z$, the solution of the weighted
normal equations for $z$ on $X$. Suppose the score and Hessian satisfy the canonical-link identities
$U(\beta) = X^\top(y - \mu(X\beta))$ and $H(\beta) = -X^\top W(\beta)X$. If the weights at $\beta$
are nonzero and $X^\top W(\beta)X$ is invertible, the Newton–Raphson step
$\beta - H(\beta)^{-1}U(\beta)$ equals the IRLS step.
