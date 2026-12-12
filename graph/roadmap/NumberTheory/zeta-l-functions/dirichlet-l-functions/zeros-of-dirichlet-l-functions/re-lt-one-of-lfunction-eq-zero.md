# Zeros of a primitive Dirichlet `L`-function have real part less than one

Let `χ` be a
primitive Dirichlet character modulo `q` with `NeZero q`. If
`DirichletCharacter.LFunction χ s = 0`, then `s.re < 1`.

Proved from Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and, for the trivial
character modulo `1`, `riemannZeta_ne_zero_of_one_le_re`.
