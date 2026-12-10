# Log Likelihood

Gaussian restricted log likelihood with the parameter-independent additive constant omitted.
Its two log determinants account for covariance and estimation of the fixed effects respectively.
It is a likelihood criterion for positive definite covariance and full column rank design.
Compare `MathlibExt.Probability.Statistics.LinearModel.remlLogLik`: for an error contrast `A`
with positive definite `A V Aᵀ`, that definition evaluates the centred Gaussian log density at
`A y`. The expression here uses the full design rather than a choice of contrasts.
