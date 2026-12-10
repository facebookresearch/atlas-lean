# Q5 Mask Matrix

The integer matrix attached to a Boolean mask on the ten vertices: the zero-based entry
`(i, j)` is `q5GraphNat` of the `i`-th `false` vertex and the `j`-th `true` vertex, as
chosen by `q5Select`. Any mask is accepted. Only for a mask with exactly five `true` entries
is this a cut matrix (it then lifts `q5CutMatrix` of the `true` set); otherwise missing rows
or columns use the fallback vertex `0`, and vertices past the fifth are dropped.
