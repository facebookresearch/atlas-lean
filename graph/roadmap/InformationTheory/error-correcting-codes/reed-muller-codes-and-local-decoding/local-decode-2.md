# Reed–Muller local decoder along a line with advice

Return `some b` when `x = z`. Otherwise set `e = chart (linePoints m x z)` and
`y = g ∘ e`, select using advice at `Function.invFun e z`, and evaluate at
`Function.invFun e x`. The result is
`(adviceCandidate d D y (interpolate y) (Function.invFun e z) b).map
  (fun P => P.eval (Function.invFun e x))`, hence `none` if no unique candidate exists.
