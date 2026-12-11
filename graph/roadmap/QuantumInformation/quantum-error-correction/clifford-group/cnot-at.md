# Controlled NOT with control `c` and target `t`

The matrix sending `|v⟩` to `|v'⟩`, where
`v'` is `v` with bit `t` replaced by `v_t + v_c`: its entry in row `u` and column `v` is `1` when
`u = Function.update v t (v t + v c)`, and `0` otherwise. For `c = t` it sends both basis
states of that qubit to `|0⟩`, so it is a gate only when `c ≠ t`.
