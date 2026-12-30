/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismGroupComplete
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Completeness through conjugation, the alternating groups, and an abelian simple group

The automorphism group of the cyclic group of order three has nontrivial center.
-/

open MulAut

variable {S : Type*} [Group S] [IsSimpleGroup S]

example (h : ∃ a b : S, a * b ≠ b * a) (φ : MulAut (MulAut S)) :
    (conj : S →* MulAut S).range.map φ.toMonoidHom = (conj : S →* MulAut S).range :=
  Subgroup.characteristic_iff_map_eq.mp (characteristic_range_conj_of_isSimpleGroup h) φ

example (h : ∃ a b : S, a * b ≠ b * a) :
    Function.Bijective (conj : MulAut S →* MulAut (MulAut S)) := by
  obtain ⟨hZ, hinn⟩ := complete_mulAut_of_isSimpleGroup h
  refine ⟨(injective_iff_map_eq_one _).mpr fun α hα => ?_, fun φ => (hinn φ).imp fun _ => Eq.symm⟩
  rw [← Subgroup.mem_bot, ← hZ, Subgroup.mem_center_iff]
  exact fun β => (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hα β)).symm

example (n : ℕ) (hn : 5 ≤ n) : Subgroup.center (MulAut (alternatingGroup (Fin n))) = ⊥ ∧
    ∀ φ : MulAut (MulAut (alternatingGroup (Fin n))), ∃ α, φ = conj α := by
  have := alternatingGroup.isSimpleGroup (α := Fin n) (by simpa)
  refine complete_mulAut_of_isSimpleGroup ?_
  by_contra! h
  have h1 : Subgroup.center (alternatingGroup (Fin n)) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun a => Subgroup.mem_center_iff.mpr fun b => h b a
  rw [alternatingGroup.center_eq_bot (by simp; omega)] at h1
  exact bot_ne_top h1

example : Subgroup.center (MulAut (Multiplicative (ZMod 3))) ≠ ⊥ := by
  intro h
  have h1 : MulEquiv.inv (Multiplicative (ZMod 3)) ∈ Subgroup.center (MulAut _) :=
    Subgroup.mem_center_iff.mpr fun α => MulEquiv.ext fun x => map_inv α x
  rw [h, Subgroup.mem_bot] at h1
  exact absurd (DFunLike.congr_fun h1 (.ofAdd 1)) (by decide)
