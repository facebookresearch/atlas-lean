# Clocks

A clock configuration is a function `u : (ℕ × Bool) → ℝ`: `u(v,false)` is the birth
budget and `u(v,true)` the death budget at binary address `v`. The root is `0`; after a
split the continuing mother is at `2v+1` and the new daughter at `2v+2`. The type is just
a coordinate space; independence and the budget distributions come from `clockLaw`.
