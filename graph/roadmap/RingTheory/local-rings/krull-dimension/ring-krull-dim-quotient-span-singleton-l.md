# A plane curve over a field has dimension at most one

For a field `F` and a nonzero
polynomial `g ∈ F[x, y]`, the Krull dimension of `F[x, y] / (g)` is at most `1`. In particular this
holds for every nonconstant `g`, so every prime of `F[x, y] / (g)` has height at most `1`.

This is the dimension of a hypersurface used for the Jacobian criterion for a plane curve over a
ring. On a fibre, take `g` to be the image of `f` in `κ(𝔭)[x, y]`; the bound applies when this
image is nonzero.

## Sources

- The Stacks Project, Definition 10.136.5 (Tag 00SP), which uses dimension `n - c` of the nonempty fibres in its definition of a relative global complete intersection `R[x_1, …, x_n] / (f_1, …, f_c)`; here `n = 2` and `c = 1`, over a field. The result here proves only the upper bound.
