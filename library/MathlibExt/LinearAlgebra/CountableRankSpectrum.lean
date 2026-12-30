/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Operators without spectrum on spaces of countable dimension

Let `φ` be an endomorphism of a complex vector space `V` such that `φ - c` is bijective for every
complex number `c`. If the dimension of `V` is at most countable, then `V` is zero.
-/

public section

open Cardinal Polynomial

namespace MathlibExt.LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem aeval_injective (φ : Module.End ℂ V)
    (h : ∀ c : ℂ, Function.Bijective (φ - algebraMap ℂ (Module.End ℂ V) c))
    {q : ℂ[X]} (hq : q ≠ 0) : Function.Injective (aeval φ q) := by
  have hσ : spectrum ℂ φ = ∅ := by
    ext c
    simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
    rw [← IsUnit.neg_iff, neg_sub]
    exact (Module.End.isUnit_iff _).2 (h c)
  by_cases hd : 0 < degree q
  · have h₀ : (0 : ℂ) ∉ spectrum ℂ (aeval φ q) := by
      rw [spectrum.map_polynomial_aeval_of_degree_pos φ q hd, hσ]
      simp
    exact ((Module.End.isUnit_iff _).1 (spectrum.zero_notMem_iff ℂ |>.1 h₀)).1
  · obtain ⟨a, rfl⟩ : ∃ a, q = C a := ⟨_, eq_C_of_degree_le_zero (not_lt.1 hd)⟩
    have ha : a ≠ 0 := fun ha ↦ hq (by simp [ha])
    intro v w hvw
    simpa [aeval_C, Module.algebraMap_end_apply, ha] using hvw

/-- A complex vector space of at most countable dimension is zero as soon as it has an endomorphism
`φ` such that `φ - c` is bijective for every complex number `c`. -/
theorem subsingleton_of_rank_le_aleph0 (φ : Module.End ℂ V)
    (h : ∀ c : ℂ, Function.Bijective (φ - algebraMap ℂ (Module.End ℂ V) c))
    (hV : Module.rank ℂ V ≤ ℵ₀) : Subsingleton V := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  choose w hw using fun c ↦ (h c).2 v
  -- The solutions of `(φ - c) (w c) = v` are linearly independent, one for each complex number.
  have hli : LinearIndependent ℂ w := by
    rw [linearIndependent_iff']
    intro s a hs
    let P (t : Finset ℂ) : ℂ[X] := ∏ c ∈ t, (X - C c)
    let q : ℂ[X] := ∑ c ∈ s, C (a c) * P (s.erase c)
    have hP (c : ℂ) (hc : c ∈ s) : aeval φ (P s) (w c) = aeval φ (P (s.erase c)) v := by
      have : P s = P (s.erase c) * (X - C c) := (Finset.prod_erase_mul s _ hc).symm
      rw [this, map_mul, mul_apply_eq_comp, ← hw c]
      simp
    have hq : aeval φ q v = 0 := by
      have := congrArg (aeval φ (P s)) hs
      rw [map_zero, map_sum] at this
      rw [← this]
      simp only [q, map_sum, LinearMap.sum_apply, map_mul, aeval_C, mul_apply_eq_comp,
        Module.algebraMap_end_apply, map_smul]
      exact Finset.sum_congr rfl fun c hc ↦ by rw [hP c hc]
    have hq₀ : q = 0 := by
      by_contra hq₀
      exact hv (aeval_injective φ h hq₀ (by rw [hq, map_zero]))
    intro c hc
    have he : eval c q = a c * eval c (P (s.erase c)) := by
      simp only [q, eval_finsetSum, eval_mul, eval_C]
      refine Finset.sum_eq_single_of_mem c hc fun c' hc' hne' ↦ ?_
      have : c ∈ s.erase c' := Finset.mem_erase.2 ⟨hne'.symm, hc⟩
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_eq_zero this (sub_self c), mul_zero]
    rw [hq₀, eval_zero] at he
    refine (mul_eq_zero.1 he.symm).resolve_right ?_
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun c' hc' ↦ sub_ne_zero.2 (Finset.mem_erase.1 hc').1.symm
  have h₁ := hli.cardinal_lift_le_rank
  have h₂ : (ℵ₀ : Cardinal) < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have h₃ := h₁.trans (Cardinal.lift_le.2 hV)
  rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0] at h₃
  exact absurd h₂ (not_lt.2 h₃)

end MathlibExt.LinearAlgebra
