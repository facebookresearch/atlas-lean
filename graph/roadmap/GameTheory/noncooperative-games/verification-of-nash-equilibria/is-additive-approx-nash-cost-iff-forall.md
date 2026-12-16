# Mixed deviations suffice for additive approximate Nash costs

For finitely many
players with finite action sets and real costs `c`, the native pure-deviation predicate
`IsAdditiveApproxNashCost ε c σ` holds if and only if `0 ≤ ε` and every real mixed
unilateral deviation `τ` satisfies `E_i(σ) ≤ E_i(τ, σ_{-i}) + ε` for every player `i`.
Roughgarden, CS364A Lecture 20, §2, gives the pure-deviation test for exact bimatrix Nash
equilibrium. The additive cost version for finitely many players is derived here.
