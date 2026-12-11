# Variance comparison for paired and independent sample means

Let `f` and `g` be
square-integrable real observations under a probability law `μ`, and let `n > 0`. Each sample
consists of `n` independent draws of law `μ`. The paired estimator uses one sample for both
observations and averages `f - g`; its variance is `(Var[f; μ] + Var[g; μ] - 2 * cov[f, g; μ]) / n`.
The separate estimator takes the difference of the means from two independent samples, one per
observation; its variance is `(Var[f; μ] + Var[g; μ]) / n`.
The paired variance is at most the separate variance exactly when the covariance is nonnegative.
