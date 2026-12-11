# The minimum defining the average squared residual is attained

Let `X` be a real `T × N`
matrix whose entry `X_it` in row `t` and column `i` is the observation of unit `i` at time `t`,
and let `F` be a `T × k` matrix with rows `F_t`. Then some `N × k` loading matrix `Λ`, with rows
`λ_i`, attains the infimum `V(k, F)` of `(1 / (NT)) ∑_i ∑_t (X_it - λ_i' F_t)²`: `V(k, F)` is the
least value of this quantity over all loading matrices.

## Sources

- derived here, from the orthogonal projection of each series `(X_it)_t` onto the column space of `F`; J. Bai and S. Ng, *Determining the number of factors in approximate factor models*, Econometrica 70(1) (2002), Section 4, p. 199, write `V(k, F)` as this minimum (the display before equation (7)).
