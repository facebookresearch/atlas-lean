# Has Deriv At log Det curve

If a real matrix curve is differentiable at `t` with velocity `H` and `A t` is invertible,
the logarithm of its absolute determinant has derivative `tr((A t)⁻¹ H)` there. For positive
determinant this is the usual log determinant; `Real.log` gives the same formula at either sign.
