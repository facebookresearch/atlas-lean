# A solution of the Lyapunov equation is positive somewhere

Let `M` and `P` be real square
matrices with `P` symmetric and `Mᵀ P + P M = 1`. If `M` has a complex eigenvalue with positive
real part, then `vᵀ P v > 0` for some real vector `v`; in particular `P` is not negative
semidefinite.

## Sources

- derived here. The proof uses the identity `uᵀ u + vᵀ v = 2 a (uᵀ P u + vᵀ P v)`, for a complex eigenvector `w = u + i v` of `M` with eigenvalue `a + i b`.
