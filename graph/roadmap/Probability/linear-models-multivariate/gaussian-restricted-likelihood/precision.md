# Precision

The matrix `P = W − W X (Xᵀ W X)⁻¹ Xᵀ W`, with `W = V⁻¹`, is defined using total matrix
inversion. When `V` is positive definite and `X` has full column rank it is the residual
precision: `P X = 0` and `P V P = P`. It can be singular even under these hypotheses.
