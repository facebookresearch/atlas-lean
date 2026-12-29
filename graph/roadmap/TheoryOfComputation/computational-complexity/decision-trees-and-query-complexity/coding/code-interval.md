# Code Interval

The `t`-th code interval (`t` counted from `0`): `[thr, 1)` if the bit `x (σ t)` is true and
`[0, thr)` if it is false, where `thr` is `thr μ σ x t`. If `0 ≤ thr ≤ 1`, as for strictly positive
weights (`thr_mem_Icc`), it is the set of values in `[0, 1)` of the `t`-th real input for which
step `t` of the decoder sets the coordinate `σ t` to `x (σ t)`, given that the decoder agrees with
`x` on the coordinates `σ s` with `s < t`. If `σ` repeats a coordinate, a later step sets it
again.
