# The isometry group of the sphere is the orthogonal group

For a real inner product space
`E`, restriction to the unit sphere is an isomorphism from `E ≃ₗᵢ[ℝ] E` onto Mathlib's isometry
group `sphere (0 : E) 1 ≃ᵢ sphere (0 : E) 1` (for the chord metric; its elements are exactly the
angle-preserving permutations of the sphere, by `isometry_iff_angle_eq`); this is its inverse.
