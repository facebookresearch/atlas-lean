/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation

import Mathlib.Tactic

/-!
# Concentration of vertex degrees
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- For a board with at most `h` missing partners per vertex, the probability of a degree differing
from `ρ n` by at least `s + ρ h` is bounded by `2n exp (-s² / (4ρ n))` under the stated rate and
deviation bounds. -/
theorem pr_degree_deviation {n h : ℕ} {H : Finset (Sym2 (Fin n))}
    (hH : ∀ v, #{x | s(v, x) ∉ H} ≤ h) {ρ s : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hs0 : 0 < s)
    (hs : s ≤ 2 * (ρ * n)) :
    pr H ρ (fun S => ∃ v, s + ρ * h ≤ |(#{y | s(v, y) ∈ S} : ℝ) - ρ * n|) ≤
      n * (2 * Real.exp (-(s ^ 2 / (4 * (ρ * n))))) := by
  classical
  have hM : 0 < ρ * n := by linarith
  have h2 : pr H ρ (fun S => ∃ v, s + ρ * h ≤ |(#{y | s(v, y) ∈ S} : ℝ) - ρ * n|) ≤
      pr H ρ (fun S => ∃ v ∈ (univ : Finset (Fin n)),
        s ≤ |(#(S ∩ ({e ∈ H | v ∈ e} : Finset (Sym2 (Fin n)))) : ℝ) -
          ρ * #({e ∈ H | v ∈ e} : Finset (Sym2 (Fin n)))|) := by
    refine pr_mono h0 h1 fun S hS => ?_
    rintro ⟨v, hv⟩
    refine ⟨v, mem_univ _, ?_⟩
    have e1 : ∀ T ⊆ H, #(T ∩ ({e ∈ H | v ∈ e} : Finset (Sym2 (Fin n)))) = #{y | s(v, y) ∈ T} := by
      intro T hT
      symm
      refine card_bij (fun y _ => s(v, y)) (fun y hy => ?_) (fun y _ z _ hyz => ?_) fun e he => ?_
      · have h3 := (mem_filter.mp hy).2
        exact mem_inter.mpr ⟨h3, mem_filter.mpr ⟨hT h3, Sym2.mem_mk_left _ _⟩⟩
      · exact Sym2.congr_right.mp hyz
      · obtain ⟨h3, h4⟩ := mem_inter.mp he
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp h4).2
        exact ⟨y, mem_filter.mpr ⟨mem_univ _, h3⟩, rfl⟩
    have e2 := e1 H Subset.rfl
    rw [inter_eq_right.mpr (filter_subset _ _)] at e2
    rw [e1 S hS, e2]
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      fun y => s(v, y) ∈ H
    rw [card_univ, Fintype.card_fin] at h3
    have h4 := hH v
    have h5 : (n : ℝ) = #{y | s(v, y) ∈ H} + #{y | s(v, y) ∉ H} := by exact_mod_cast h3.symm
    have h6 : (#{y | s(v, y) ∉ H} : ℝ) ≤ h := by exact_mod_cast h4
    have h7 : ρ * n - ρ * #{y | s(v, y) ∈ H} ≤ ρ * h := by
      rw [h5]; nlinarith
    have h8 : 0 ≤ ρ * n - ρ * #{y | s(v, y) ∈ H} := by
      rw [h5]
      have : (0 : ℝ) ≤ #{y | s(v, y) ∉ H} := by positivity
      nlinarith
    rcases le_abs.mp hv with h9 | h9
    · exact le_abs.mpr (.inl (by nlinarith))
    · exact le_abs.mpr (.inr (by linarith))
  refine h2.trans ((pr_exists_le univ _ h0 h1).trans ?_)
  refine (sum_le_sum fun v _ => pr_card_deviation (filter_subset _ _) h0 h1 hM ?_ hs0 hs).trans ?_
  · have h3 : #({e ∈ H | v ∈ e} : Finset (Sym2 (Fin n))) ≤ n := by
      refine (card_le_card_of_injOn (t := univ)
        (fun e => if h : v ∈ e then Sym2.Mem.other' h else v)
          (fun _ _ => mem_coe.mpr (mem_univ _)) fun e he f hf hef => ?_).trans
          (by rw [card_univ, Fintype.card_fin])
      have he' := (mem_filter.mp he).2
      have hf' := (mem_filter.mp hf).2
      simp only [he', hf', dite_true] at hef
      rw [← Sym2.other_spec' he', ← Sym2.other_spec' hf', hef]
    have : (#({e ∈ H | v ∈ e} : Finset (Sym2 (Fin n))) : ℝ) ≤ n := by exact_mod_cast h3
    gcongr
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end MathlibExt.GraphTheory.HamiltonCyclePacking
