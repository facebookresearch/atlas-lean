# Is Quillen Equivalence iff original words

The adjunction `adj` is a Quillen equivalence iff the unit composite `adj.unit.app (q.Q.obj
X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))` is weak for every `X : C` and the counit composite
`L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)` is weak for every `Y : D`.
