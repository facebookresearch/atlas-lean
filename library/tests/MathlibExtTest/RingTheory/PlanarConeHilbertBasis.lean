/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PlanarConeHilbertBasis
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A Hilbert basis for two generators on the same ray -/

private def rayBasis :=
  PlanarCone.hilbertBasis (2, 0) (3, 0) (by decide) (by decide) (by
    intro r hr h
    have h₁ := congrArg Prod.fst h
    norm_num at h₁
    linarith)

-- The basis includes the primitive lattice point even though neither ray generator is primitive.
example : rayBasis.val = ({(1, 0)} : Set (ℤ × ℤ)) := by
  let S : Set (ℤ × ℤ) := {(1, 0)}
  have hS : (AddSubmonoid.closure S : Set (ℤ × ℤ)) =
      {x : ℤ × ℤ | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        ((x.1 : ℝ), (x.2 : ℝ)) =
          (s * ((2 : ℤ) : ℝ) + t * ((3 : ℤ) : ℝ), s * ((0 : ℤ) : ℝ) + t * ((0 : ℤ) : ℝ))} := by
    ext x
    change x ∈ AddSubmonoid.closure {(1, 0)} ↔ _
    rw [AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨(n : ℝ) / 2, 0, by positivity, le_rfl, ?_⟩
      apply Prod.ext
      · change ((n • (1 : ℤ) : ℤ) : ℝ) = _
        norm_num [nsmul_eq_mul]
      · change ((n • (0 : ℤ) : ℤ) : ℝ) = _
        simp
    · rintro ⟨s, t, hs, ht, h⟩
      simp only [Prod.ext_iff, Int.cast_zero, mul_zero, add_zero] at h
      have hx : 0 ≤ (x.1 : ℝ) := h.1.trans_ge (by positivity)
      have hy : x.2 = 0 := by exact_mod_cast h.2
      refine ⟨x.1.toNat, Prod.ext ?_ ?_⟩
      · change x.1.toNat • (1 : ℤ) = x.1
        simpa [nsmul_eq_mul] using Int.toNat_of_nonneg (by exact_mod_cast hx)
      · change x.1.toNat • (0 : ℤ) = x.2
        simp [hy]
  have hle : rayBasis.val ⊆ S := rayBasis.property.2 hS
  refine hle.antisymm (Set.singleton_subset_iff.mpr ?_)
  by_contra h
  have hempty : rayBasis.val = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ?_
    have he : x = (1, 0) := Set.mem_singleton_iff.mp (hle hx)
    simpa [he] using hx
  have heq : AddSubmonoid.closure rayBasis.val = AddSubmonoid.closure S :=
    SetLike.coe_set_eq.mp (rayBasis.property.1.trans hS.symm)
  have hz : (1, 0) ∈ AddSubmonoid.closure rayBasis.val := by
    rw [heq]
    exact AddSubmonoid.subset_closure (by simp [S])
  simp [hempty] at hz
