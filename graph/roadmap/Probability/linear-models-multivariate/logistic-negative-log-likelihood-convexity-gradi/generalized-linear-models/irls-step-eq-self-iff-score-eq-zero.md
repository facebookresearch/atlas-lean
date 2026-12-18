# Fixed points of iteratively reweighted least squares under the canonical link

For a design
$X$, responses $y$, a mean function $\mu$ and a weight function $V$, write $\eta = X\beta$,
$W(\beta) = \operatorname{diag}(V(\eta_i))$, the working response
$z_i = \eta_i + (y_i - \mu(\eta_i))/V(\eta_i)$, and let the IRLS step be the closed-form weighted
least-squares candidate for $z$ on $X$ with weights $V(\eta_i)$. Suppose the score and Hessian
satisfy the canonical-link identities $U(\beta) = X^\top(y - \mu(X\beta))$ and
$H(\beta) = -X^\top W(\beta)X$. If the weights at $\beta$ are nonzero and $X^\top W(\beta)X$ is
invertible, $\beta$ is a fixed point of the IRLS step if and only if $U(\beta) = 0$.
