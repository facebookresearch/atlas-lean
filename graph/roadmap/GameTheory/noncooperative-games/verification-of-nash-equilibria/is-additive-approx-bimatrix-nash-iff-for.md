# Mixed deviations suffice for additive approximate bimatrix Nash

For real payoff
matrices `A` and `B` on finite row and column sets, the native pure-deviation predicate
`IsAdditiveApproxBimatrixNash ε A B x y` holds if and only if `0 ≤ ε` and all real mixed
row and column payoff upper bounds hold: `x'ᵀAy ≤ xᵀAy + ε` for every mixed row strategy
`x'`, and `xᵀBy' ≤ xᵀBy + ε` for every mixed column strategy `y'`. Both players maximize.
This is the affine form of Christos H. Papadimitriou, *Algorithmic Game Theory* §2.6.6.
