/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.BlockExtraction
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Iterating extraction to six disjoint blocks

Every removal costs less than two thirds. Starting above mass six leaves enough mass for
the last extraction, unless an interval core has already been found.
-/

open Filter Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem build_blocks {S : Finset ℕ} {P : Finset ℕ → Prop}
    (hpick : ∀ J ⊆ S, 8 / 3 ≤ ρ[J] → ∃ T ⊆ J, P T ∧ ρ[T] < 2 / 3) (k : ℕ) :
    ∀ J ⊆ S, 2 + k * (2 / 3 : ℝ) ≤ ρ[J] → ∃ f : Fin k → Finset ℕ,
      (∀ i, f i ⊆ J ∧ P (f i)) ∧ Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  induction k with
  | zero =>
    intro J _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun ⦃i⦄ ↦ i.elim0⟩
  | succ k ih =>
    intro J hJS hm
    rw [Nat.cast_succ] at hm
    obtain ⟨T, hTJ, hT, hcost⟩ := hpick J hJS (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have he : ρ[J \ T] = ρ[J] - ρ[T] := sum_sdiff_eq_sub hTJ
    obtain ⟨f, hf, hdis⟩ := ih (J \ T) (sdiff_subset.trans hJS) (by linarith)
    have hdT (i) : Disjoint T (f i) := disjoint_left.mpr fun ⦃n⦄ hn hi ↦
      (mem_sdiff.mp ((hf i).1 hi)).2 hn
    refine ⟨Fin.cons T f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using And.intro hTJ hT
      | succ i => simpa only [Fin.cons_succ] using And.intro ((hf i).1.trans sdiff_subset) (hf i).2
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa only [Fin.cons_zero, Fin.cons_succ] using hdT j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using (hdT i).symm
        | succ j => exact hdis (fun h ↦ hij (congrArg Fin.succ h))

/-- Every admissible family of reciprocal mass above six either contains an interval core
or contains six pairwise disjoint small blocks, at all sufficiently large scales. -/
public theorem eventually_core_or_six_blocks : ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, AdmissibleDenominator B n) → 6 < (∑ n ∈ S, (n : ℝ)⁻¹) →
      (∃ D ⊆ S, IsIntervalCore B D) ∨ (∃ f : Fin 6 → Finset ℕ,
        (∀ i, f i ⊆ S ∧ IsSmallBlock B (f i)) ∧ Pairwise (fun i j ↦ Disjoint (f i) (f j))) := by
  filter_upwards [eventually_extract_core_or_block] with B hstep
  intro S hS hm
  by_cases h : ∃ D ⊆ S, IsIntervalCore B D
  · exact Or.inl h
  right
  apply build_blocks (S := S) _ 6 S Subset.rfl
  · norm_num
    exact hm.le
  · intro J hJS hmass
    rcases hstep J (fun n hn ↦ hS n (hJS hn)) hmass with ⟨D, hd, hc⟩ | ⟨T, ht, hb⟩
    · exact (h ⟨D, hd.trans hJS, hc⟩).elim
    · exact ⟨T, ht, hb, hb.2.2.1⟩

end MathlibExt.NumberTheory.CrootUnitFractions
