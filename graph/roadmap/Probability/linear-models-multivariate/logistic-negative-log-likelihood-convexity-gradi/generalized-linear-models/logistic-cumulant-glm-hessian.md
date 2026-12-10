# The GLM Hessian matrix of the logistic cumulant

For a design matrix $X$, offset $o$ and
coefficients $\beta$, let $\eta = X\beta + o$ and $\sigma$ the logistic function. At unit
dispersion, the GLM Hessian matrix $-X^\top W(\beta) X/\varphi$ (working weights $W_i = V(\eta_i)$)
of the logistic cumulant is

$$-X^\top W X, \qquad W = \operatorname{diag}\bigl(\sigma(\eta_i)(1 - \sigma(\eta_i))\bigr).$$

The companion result `CanonicalCumulant.hasFDerivAt_glmScore` gives that this matrix is the
derivative of the score, the Hessian of the log-likelihood in $\beta$.
