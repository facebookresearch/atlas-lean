# Is Totally Isotropic

A submodule `W` is *totally isotropic* for the bilinear form `B` if it is contained in its
orthogonal complement `B.orthogonal W`, that is, `B x y = 0` for all `x, y ∈ W`
(see `isTotallyIsotropic_iff`). In symplectic linear algebra such a subspace is called an
*isotropic subspace*; *totally isotropic* is the name in the language of quadratic forms. For a
nonzero submodule the condition implies that it contains a nonzero isotropic vector (so the
restriction is not anisotropic in the sense of `QuadraticMap.Anisotropic`), but not conversely;
for an alternating form every vector is isotropic.

Not to be confused with `QuadraticMap.IsTotallyIsotropic` (`Q x = 0` on the submodule): for the
quadratic map `Q = LinearMap.BilinMap.toQuadraticMap B`, `x ↦ B x x`, that condition follows from
this one and is equivalent to it when `B` is symmetric and
`2` is invertible, but it is strictly weaker in general; for an alternating form every submodule
is totally isotropic for `LinearMap.BilinMap.toQuadraticMap B`.
