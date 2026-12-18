# Off-diagonal entries of a reduced form

Let `Y = (y_{ij})` be a positive definite real
symmetric `g × g` matrix that is reduced in the sense of Minkowski (`Matrix.IsMinkowskiReduced`).
Then

$$2 \, |y_{kl}| \le y_{kk} \qquad (k < l),$$

and so `|y_{ij}| ≤ ½ min(y_{ii}, y_{jj})` for all `i ≠ j`.

The second bound follows from the first, the symmetry of `Y` and the monotonicity of the diagonal
(`Matrix.IsMinkowskiReduced.monotone_diag`): for `k < l`, `y_{kk}` is the smaller of the two
diagonal entries.

## Sources

- S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, §6, p. 157 (for `y` satisfying (S.3), `|y_{i,j}| ≤ ½ y_i`, stated without proof).
