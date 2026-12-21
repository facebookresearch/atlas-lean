# Has Deriv At det one add smul

The derivative of `s ↦ det (1 + s • M)` at `s = 0` is the trace of `M`. The determinant is the
polynomial `det (1 + X • M)` evaluated at `s`, whose linear coefficient is `tr M`
(`Matrix.derivative_det_one_add_X_smul`).
