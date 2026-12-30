/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PrunedCMJ

/-!
# Tests for pruned CMJ observations
-/

open Pruned Set MeasureTheory
open scoped ENNReal NNReal

/-- A mark at the cutoff removes the child and its children, regardless of their marks. -/
example (z : Tree) (u : Addr → ℝ) (α : Program) (i j : ℕ)
    (h : u [j] = (α (z.birth [j]).toNNReal).val) :
    [j] ∉ kept z u α ∧ [i, j] ∉ kept z u α := by
  have hj : ¬live z u α [j] := by simp [live, h]
  exact ⟨hj, fun hij => hj ((kept_pruning z u α).2 _ _ hij).2⟩

-- A single ancestor with an infinite lifetime and no children.
private noncomputable def lone : Tree where
  birth a := if a = [] then 0 else ∞
  life _ := ∞
  root := rfl
  born := by simp
  finite := by
    intro t
    refine (finite_singleton []).subset fun a ha => ?_
    by_contra h
    have hne : a ≠ [] := h
    simp [hne] at ha

/-- The lone ancestor survives forever, and the count of births after time zero is zero. -/
example (u : Addr → ℝ) (α : Program) :
    extinct lone (kept lone u α) = ∞ ∧ birthCount ∞ lone (kept lone u α) = 0 := by
  have hs : kept lone u α = {[]} := by
    ext a
    cases a <;> simp [kept, live, lone]
  rw [hs]
  simp [extinct, population, birthCount, lone, eq_empty_iff_forall_notMem]

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (L : Law Ω U)

/-- A functional identically equal to infinity never reaches a positive quantile at
any finite threshold. -/
example (α : Program) {p : ℝ≥0∞} (hp : 0 < p) : quant L (fun _ _ => ∞) α p = ∞ := by
  have h : {x : ℝ≥0∞ | x < ∞ ∧ p ≤ cdf L (fun _ _ => ∞) α x} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨hx, hle⟩
    simp [cdf, value, not_le.mpr hx, hp.not_ge] at hle
  rw [quant, h, sInf_empty]

/-- The same coupling orders peak, total size, survival and extinction. -/
example (α β : Program) (h : α ≤ β) (t : ℝ≥0) :
    Ordered L peak α β ∧ Ordered L (birthCount ∞) α β ∧
      Ordered L (survives t) α β ∧ Ordered L extinct α β := by
  exact ⟨(pruningOrder L _ peak_mono _ _ h).1,
    (pruningOrder L _ (birthCount_mono ∞) _ _ h).1, pruningOrder L _ (survives_mono t) _ _ h⟩
