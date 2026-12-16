# Equiv Tangent Space

On a Hausdorff smooth manifold `M` modelled on a finite-dimensional real space, whose model with
corners `I` has no boundary (`I.Boundaryless`, so that the range of `I` is all of `E`), the point
derivations at `p` of the algebra of smooth real functions form a real vector space linearly
equivalent to the tangent space at `p`. The inverse equivalence sends a tangent vector `v` to the
derivation `f ↦ mfderiv I 𝓘(ℝ) f p v` (`PointDerivation.equivTangentSpace_symm_apply_apply`), and
the equivalence sends a point derivation `D` to the unique tangent vector `v` with
`D f = mfderiv I 𝓘(ℝ) f p v` for every smooth `f` (`PointDerivation.mfderiv_equivTangentSpace`).
