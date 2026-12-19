/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.ContractiveInnerProduct
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.ContractiveInnerProduct

private def block (a : ℂ) : End ℂ (ℂ × ℂ) :=
  a • 1 + (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)

private theorem block_eigen_iff (a b : ℂ) : (block a).HasEigenvalue b ↔ b = a := by
  constructor
  · intro hb
    obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
    by_contra hba
    have hy : (a - b) * x.2 = 0 := by
      have h := congrArg Prod.snd hx.apply_eq_smul
      change a * x.2 + 0 = b * x.2 at h
      linear_combination h
    have hx₂ := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr (Ne.symm hba))
    have hx₁ : (a - b) * x.1 = 0 := by
      have h := congrArg Prod.fst hx.apply_eq_smul
      change a * x.1 + x.2 = b * x.1 at h
      rw [hx₂, add_zero] at h
      linear_combination h
    exact hx.2 (Prod.ext ((mul_eq_zero.mp hx₁).resolve_left (sub_ne_zero.mpr (Ne.symm hba))) hx₂)
  · intro h
    subst b
    apply End.hasEigenvalue_of_hasEigenvector (x := ((1, 0) : ℂ × ℂ))
    refine ⟨End.mem_eigenspace_iff.mpr ?_, by simp⟩
    change (a * 1 + 0, a * 0 + 0) = (a * 1, a * 0)
    simp

-- A defective block is allowed strictly inside the disk, but not on its boundary.
example (a : ℂ) : (∃ G : InnerProductSpace.Core ℂ (ℂ × ℂ),
    ∀ x, (G.inner (block a x) (block a x)).re ≤ (G.inner x x).re) ↔ ‖a‖ < 1 := by
  rw [(block a).exists_contractive_inner_iff]
  constructor
  · rintro ⟨hd, hb⟩
    refine (hd a ((block_eigen_iff a a).mpr rfl)).lt_of_ne fun heq ↦ ?_
    let x : ℂ × ℂ := (0, 1)
    have hgen : x ∈ (block a).maxGenEigenspace a := by
      apply ((block a).mem_maxGenEigenspace a x).mpr
      refine ⟨2, ?_⟩
      simp [block, add_sub_cancel_left, pow_two, mul_apply_eq_comp, x]
    have he := End.mem_eigenspace_iff.mp ((hb a heq) ▸ hgen)
    have he₁ := congrArg Prod.fst he
    change a * 0 + 1 = a * 0 at he₁
    simp at he₁
  · intro h
    refine ⟨fun b hb ↦ ((block_eigen_iff a b).mp hb) ▸ h.le, fun b hb ↦ ?_⟩
    have hn : ¬ (block a).HasEigenvalue b := by
      intro he
      exact h.ne ((block_eigen_iff a b).mp he ▸ hb)
    have hgen : (block a).maxGenEigenspace b = ⊥ := by
      by_contra hm
      exact hn ((show (block a).HasUnifEigenvalue b ⊤ from hm).lt zero_lt_one)
    exact hgen.trans (not_ne_iff.mp hn).symm

-- For an isometry, the criterion gives semisimplicity on the unit circle in the original metric.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : End ℂ E) (h : ∀ x, ‖T x‖ = ‖x‖) {a : ℂ} (ha : ‖a‖ = 1) :
    T.maxGenEigenspace a = T.eigenspace a := by
  apply ((T.exists_contractive_inner_iff.mp ⟨InnerProductSpace.toCore, ?_⟩).2 a ha)
  intro x
  change RCLike.re (inner ℂ (T x) (T x)) ≤ RCLike.re (inner ℂ x x)
  simp only [inner_self_eq_norm_sq, h, le_rfl]

end MathlibExtTest.LinearAlgebra.Eigenspace.ContractiveInnerProduct
