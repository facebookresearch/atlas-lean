/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.BinaryDihedralSpaceForm

/-! # A quarter turn in the quaternionic cover, with its actual endpoint and sheet -/

open BinaryDihedral Quaternion Set
open scoped Real unitInterval
noncomputable section
namespace QuaternionCoverTest

private abbrev J : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private abbrev θ (t : I) : ℝ := (t : ℝ) * (Real.pi / 2)
private def arc : C(I, Sphere) := ⟨fun t ↦
  ⟨(Real.cos (θ t) : ℍ[ℝ]) + Real.sin (θ t) • J, mem_sphere_zero_iff_norm.mpr (by
    let q : ℍ[ℝ] := (Real.cos (θ t) : ℍ[ℝ]) + Real.sin (θ t) • J
    have h : Quaternion.normSq q = 1 := by
      simp [q, Quaternion.normSq_def', J]
    have e := Quaternion.normSq_eq_norm_mul_self q
    change ‖q‖ = 1; nlinarith [norm_nonneg q])⟩, by
    apply Continuous.subtype_mk
    exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp (by fun_prop [θ]))).add
      ((Real.continuous_sin.comp (by fun_prop [θ])).smul continuous_const)⟩
private lemma arc_start : arc 0 = 1 := by apply Subtype.ext; simp [arc, θ]; rfl
private lemma arc_end : arc 1 = representation 2 (.xa 0) * 1 := by
  rw [mul_one]; apply Subtype.ext
  rw [representation_xa]; simp [arc, θ, J, Real.cos_pi_div_two, Real.sin_pi_div_two]

private def loop : Path (project 2 (1 : Sphere)) (project 2 1) where
  toFun := project 2 ∘ arc
  continuous_toFun := (spherical_cover 2).2.1.continuous.comp arc.continuous
  source' := congrArg (project 2) arc_start
  target' := (project_eq_iff 2 _ _).mpr ⟨.xa 0, arc_end.symm⟩

-- The lift from 1 ends at j. Its label is j⁻¹, and it does not close in the double cover.
example : label 2 ⟨1, rfl⟩ (.fromPath (.mk loop)) = (.xa 2 : QuaternionGroup 2) ∧
    projectRotation 2 (arc 1) ≠ projectRotation 2 (arc 0) := by
  have h := (label_eq_iff 2 ⟨1, rfl⟩ loop arc rfl arc_start (.xa 0)).mpr arc_end
  have inv : (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ = .xa 2 := by decide
  refine ⟨h.trans inv, ?_⟩
  intro hc
  have hx := (rotation_closes_iff 2 ⟨1, rfl⟩ loop arc rfl arc_start).mp hc
  rw [h, inv, mem_rotations_iff] at hx
  obtain ⟨_, eq⟩ := hx; cases eq

-- Changing the spherical mark from 1 to j swaps a and a⁻¹ in Q₈.
example : ∃ γ : FundamentalGroup (Space 2) (project 2 1),
    ∃ w : project 2 ⁻¹' {project 2 1}, w.val = representation 2 (.xa 0) * 1 ∧
      label 2 ⟨1, rfl⟩ γ = .a 1 ∧ label 2 w γ = .a 3 := by
  let v : project 2 ⁻¹' {project 2 1} := ⟨1, rfl⟩
  let γ := (label 2 v).symm (.a 1)
  let w : project 2 ⁻¹' {project 2 1} := ⟨representation 2 (.xa 0) * 1,
    (project_eq_iff 2 _ _).mpr ⟨.xa 0, rfl⟩⟩
  have e : label 2 v γ = .a 1 := (label 2 v).apply_symm_apply _
  refine ⟨γ, w, rfl, e, ?_⟩
  rw [label_change_mark 2 v w (.xa 0) rfl, e]; decide

-- The rotation a and the quaternion j both have order four in the fundamental group,
-- but only the former comes from the intermediate cover. Order alone cannot detect the sheet.
example : let v := (1 : Sphere)
    let mark : project 2 ⁻¹' {project 2 v} := ⟨v, rfl⟩
    let inc := FundamentalGroup.mapOfEq (BinaryDihedral.compare 2) (compare_projectRotation 2 v)
    ∃ g h : FundamentalGroup (Space 2) (project 2 v), label 2 mark g = .a 1 ∧
      label 2 mark h = .xa 0 ∧ orderOf g = 4 ∧ orderOf h = 4 ∧ g ∈ inc.range ∧ h ∉ inc.range := by
  intro v mark inc
  let e := label 2 mark
  refine ⟨e.symm (.a 1), e.symm (.xa 0), e.apply_symm_apply _, e.apply_symm_apply _, ?_, ?_, ?_, ?_⟩
  · rw [e.symm.orderOf_eq, QuaternionGroup.orderOf_a_one]
  · rw [e.symm.orderOf_eq, QuaternionGroup.orderOf_xa]
  · apply (mem_compare_range_iff 2 v _).mpr
    rw [show label 2 ⟨v, rfl⟩ (e.symm (.a 1)) = .a 1 from e.apply_symm_apply _, mem_rotations_iff]
    exact ⟨1, rfl⟩
  · intro hh
    have h := (mem_compare_range_iff 2 v _).mp hh
    rw [show label 2 ⟨v, rfl⟩ (e.symm (.xa 0)) = .xa 0 from e.apply_symm_apply _,
      mem_rotations_iff] at h
    obtain ⟨_, eq⟩ := h; cases eq

-- At m=1 the full group is cyclic of order four; there are still two intermediate sheets.
example : Nat.card (project 1 ⁻¹' {project 1 (1 : Sphere)}) = 4 ∧
    Nat.card (BinaryDihedral.compare 1 ⁻¹' {project 1 (1 : Sphere)}) = 2 :=
  ⟨(spherical_cover 1).2.2 _, (rotation_double_cover 1).2 _⟩

end QuaternionCoverTest
