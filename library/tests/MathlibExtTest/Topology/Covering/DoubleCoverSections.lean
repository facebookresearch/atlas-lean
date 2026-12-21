/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.DoubleCoverSections
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # The complex squaring cover and a split double cover -/

open Set Function Topology IsCoveringMap.DoubleCover

noncomputable section

private abbrev P := {z : ℂ // z ≠ 0}
private abbrev squareMap (z : P) : P := ⟨z.val ^ 2, pow_ne_zero _ z.property⟩

private lemma two_roots (w : P) : Nat.card (squareMap ⁻¹' {w}) = 2 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w.val (by decide : 0 < 2)
  have hn : z ≠ 0 := by
    rintro rfl; exact w.property (by simpa using hz.symm)
  let a : P := ⟨z, hn⟩
  let b : P := ⟨-z, neg_ne_zero.mpr hn⟩
  have hab : a ≠ b := fun h => hn (by
    have e : z = -z := congrArg Subtype.val h
    linear_combination (1 / 2 : ℂ) * e)
  apply Set.ncard_eq_two.mpr
  refine ⟨a, b, hab, ?_⟩
  ext u
  change (squareMap u = w) ↔ u = a ∨ u = b
  rw [Subtype.ext_iff]; change u.val ^ 2 = w.val ↔ _
  rw [← hz, sq_eq_sq_iff_eq_or_eq_neg]
  exact or_congr (Subtype.ext_iff (a1 := u) (a2 := a)).symm
    (Subtype.ext_iff (a1 := u) (a2 := b)).symm

-- Every nonzero complex number has two square roots, but there is no global continuous choice.
example : (∀ w, Nat.card (squareMap ⁻¹' {w}) = 2) ∧ IsEmpty (Sections squareMap) := by
  have : PathConnectedSpace P :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
      (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
  refine ⟨two_roots, ⟨fun s => ?_⟩⟩
  exact ((section_iff_split (isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)) two_roots).1.mp
    ⟨s⟩) inferInstance

private def sheet (b : Bool) : Sections (Prod.fst : ℝ × Bool → ℝ) :=
  ⟨⟨fun x => (x, b), continuous_id.prodMk continuous_const⟩, fun _ => rfl⟩

-- For the split cover, evaluation gives a unique section through (0,true); it then
-- takes (7,true), not (7,false), at the other test point.
example : (∃! s : Sections (Prod.fst : ℝ × Bool → ℝ), s.val 0 = (0, true)) ∧
    ∀ s : Sections (Prod.fst : ℝ × Bool → ℝ), s.val 0 = (0, true) → s.val 7 = (7, true) := by
  let p := (Prod.fst : ℝ × Bool → ℝ)
  have hp : IsCoveringMap p := by
    have hb : IsCoveringMap (fun _ : Bool => ()) := .of_discreteTopology _
    exact (IsCoveringMap.prodMap (Homeomorph.refl ℝ).isCoveringMap hb).homeomorph_comp
      (Homeomorph.prodUnique ℝ Unit)
  have h₂ (x : ℝ) : Nat.card (p ⁻¹' {x}) = 2 := by
    apply Set.ncard_eq_two.mpr
    refine ⟨(x, false), (x, true), by simp, ?_⟩
    ext ⟨y, b⟩; cases b <;> simp [p]
  have bij := bijective_section_evaluation hp h₂ ⟨sheet false⟩ 0
  have eq (s : Sections p) (hs : s.val 0 = (0, true)) : s = sheet true :=
    bij.injective (Subtype.ext hs)
  exact ⟨⟨sheet true, rfl, eq⟩, fun s hs => congrArg (fun a : Sections p => a.val 7) (eq s hs)⟩
