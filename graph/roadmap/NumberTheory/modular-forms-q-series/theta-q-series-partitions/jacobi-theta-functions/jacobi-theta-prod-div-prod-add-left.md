# Theta ratios are invariant under $z \mapsto z + 1$

For `a b : Fin d → ℂ` and all $z, \tau$,
the value of `(∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ` is unchanged when $z$
is replaced by $z + 1$ (with Lean's convention $x / 0 = 0$, at every $z$).
