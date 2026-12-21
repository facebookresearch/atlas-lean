# A long-code specification pairs coordinate tables with their folding and distance laws

A bundle, for `n` labels, of the
long-code function and the folded predicate over tables on the `n`-dimensional cube,
together with their basic properties. `longCode a` is the dictator table indexed by `a`
(`longCode_eq`); `folded` holds exactly of the folded (odd) tables (`IsFolded`,
`folded_iff`). Long codes are folded (`longCode_folded`); folded tables have vanishing
Fourier coefficients at sets of even cardinality (`folded_fourier_odd`); distinct long
codes are at relative distance `1/2` (`longCode_dist`); and each long code is the
Hadamard encoding of the unit vector `e_a` (`longCode_hadamard`).
