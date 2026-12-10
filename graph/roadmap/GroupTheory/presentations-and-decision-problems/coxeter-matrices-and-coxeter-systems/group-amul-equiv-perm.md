# The Coxeter group of type `Aₙ` is the symmetric group `S_{n+1}`

The Coxeter group of
`CoxeterMatrix.A n` is isomorphic to `Equiv.Perm (Fin (n + 1))`, the `i`-th simple reflection going
to the adjacent transposition `Equiv.swap i.castSucc i.succ` (`groupAMulEquivPerm_simple`).
