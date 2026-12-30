/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Topology.Covering.Lemmas

@[expose] public section

/-!
# Hadamard–Caccioppoli global inverse theorem

A proper `C^∞` local diffeomorphism `ℝⁿ → ℝⁿ` is a global `C^∞`
diffeomorphism.
-/

noncomputable section

open scoped Manifold ContDiff

namespace MathlibExt.Geometry.Manifold.HadamardGlobalInverseWanted

/--
**Hadamard–Caccioppoli global inverse theorem.** Let $n \in \mathbb{N}$ and let
$f : \mathbb{R}^n \to \mathbb{R}^n$ be a proper map that is a $C^\infty$ local diffeomorphism.
Then $f$ is a global $C^\infty$ diffeomorphism: there is a $C^\infty$ diffeomorphism
$\Phi : \mathbb{R}^n \to \mathbb{R}^n$ whose underlying map is $f$.

Source: J. Hadamard, Bull. Soc. Math. France 34 (1906) 71–84; R. Caccioppoli, Rend. Sem. Mat.
Univ. Padova 3 (1932); F.-C. Plastock, Trans. Amer. Math. Soc. 200 (1974) extension to Banach
spaces; J. Lee, Riemannian Manifolds? Lean states Euclidean `ℝⁿ = EuclideanSpace ℝ (Fin n)`
specialization with `IsProperMap` and `IsLocalDiffeomorph` hypotheses.
Proves `Wanted` entry `hadamard_caccioppoli_global_inverse`.
-/
theorem hadamard_caccioppoli_global_inverse
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf_proper : IsProperMap f)
    (hf_local : IsLocalDiffeomorph (𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) f) :
    ∃ (Φ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)), ⇑Φ = f := by
  have hhome : IsLocalHomeomorph f := hf_local.isLocalHomeomorph
  have hfin : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), (f ⁻¹' {x}).Finite := by
    intro x _
    have hdisc : IsDiscrete (f ⁻¹' {x}) :=
      hhome.isLocalHomeomorphOn.isDiscrete_of_image
        (Set.subsingleton_singleton.isDiscrete.mono (Set.image_preimage_subset f {x}))
    exact (hf_proper.isCompact_preimage isCompact_singleton).finite hdisc
  have hcov : IsCoveringMap f :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (hf_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfin
        hhome.isLocalHomeomorphOn)
  choose g hg using Function.bijective_iff_has_inverse.mp
    hcov.isHomeomorph_of_pathConnectedSpace.bijective
  refine ⟨
    { toFun := f
      invFun := g
      left_inv := hg.1
      right_inv := hg.2
      contMDiff_toFun := hf_local.contMDiff
      contMDiff_invFun := fun y ↦ ?_ }, rfl⟩
  have h := hf_local (g y)
  rw [← hg.2 y]
  exact h.contMDiffAt_localInverse.congr_of_eventuallyEq
    (h.localInverse_eventuallyEq_right.mono fun y' hy' ↦ (congrArg g hy').symm.trans (hg.1 _))

end MathlibExt.Geometry.Manifold.HadamardGlobalInverseWanted
