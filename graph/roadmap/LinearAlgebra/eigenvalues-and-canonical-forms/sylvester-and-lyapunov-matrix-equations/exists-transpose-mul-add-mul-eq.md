# The Lyapunov equation without stability

Let `M` be a real square matrix such that no two
complex eigenvalues of `M` (equal or not) add up to `0`. Then for every symmetric `D` there is a
symmetric `P` with `Mᵀ P + P M = D`.

## Sources

- derived here from Sylvester's theorem, through the Sylvester equation (`exists_mul_sub_mul_eq_of_disjoint`) with `B = Mᵀ` and `C = -M`, averaging the solution with its transpose.
