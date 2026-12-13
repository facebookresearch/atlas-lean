# Holds

The sentence `φ` holds in `X` when there are scalars `x : Fin φ.es → ℝ` and points
`y : Fin φ.ep → X` such that for all scalars `u : Fin φ.us → ℝ` and points `v : Fin φ.up → X`
the matrix holds: `∃ x y, ∀ u v, φ.matrix.Realize (Fin.append x u) (Fin.append y v)`. The
existential choices must work for *every* universal assignment; they may not depend on it.
