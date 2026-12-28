/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.AmortizedCellProbe

/-!
# Amortized cell-probe cost tests
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

open scoped NNReal

-- Forgetting the address bound of `dynamicCellProbeStructure` gives a structure with the same
-- costs and correctness mode.
example (S U Q A : ℕ → Type) (initial : (n : ℕ) → S n) (update : (n : ℕ) → S n → U n → S n)
    (answer : (n : ℕ) → S n → Q n → A n) (cells width : ℕ → ℕ) (t_u t_q : ℕ → ℝ≥0)
    (lasVegas : Bool)
    (x : dynamicCellProbeStructure S U Q A initial update answer cells width t_u t_q lasVegas) :
    amortizedCellProbeStructure S U Q A initial update answer cells width t_u t_q lasVegas :=
  ⟨x.1, x.2.2⟩

/-- Two zero-bit cells, initially zero, and programs that return at once without probing. -/
private noncomputable def silent : DynamicPrograms Unit Unit Unit 2 0 :=
  (PMF.pure (fun _ => 0), fun _ => PMF.pure (.pure ()), fun _ => PMF.pure (.pure ()))

/-- Every run of `silent` keeps the initial memory and makes no probe. -/
private theorem runOperations_silent (ops : List (Unit ⊕ Unit)) :
    ∃ a, runOperations silent ops = PMF.pure ((fun _ => 0 : Memory 2 0), 0, a) := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨none, by simp [runOperations, silent, PMF.pure_map]⟩
  | append_singleton ops op ih =>
    obtain ⟨a, h⟩ := ih
    simp only [runOperations, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
    rw [h]
    rcases op with u | q
    · exact ⟨none, by simp [silent, Program.run, PMF.pure_map]⟩
    · exact ⟨some (), by simp [silent, Program.run, PMF.pure_map]⟩

/-- A query at the end of a run of `silent` is answered. -/
private theorem runOperations_silent_query (ops : List (Unit ⊕ Unit)) :
    runOperations silent (ops ++ [Sum.inr ()]) =
      PMF.pure ((fun _ => 0 : Memory 2 0), 0, some ()) := by
  obtain ⟨a, h⟩ := runOperations_silent ops
  simp only [runOperations, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
  rw [h]
  simp [silent, Program.run, PMF.pure_map]

-- Two cells of zero bits: more cells than a word can address, so main's address bound fails.
example : IsEmpty (dynamicCellProbeStructure (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
    (fun _ => Unit) (fun _ => ()) (fun _ _ _ => ()) (fun _ _ _ => ()) (fun _ => 2) (fun _ => 0)
    0 0 true) :=
  ⟨fun x => absurd (x.2.1 0) (by norm_num)⟩

-- The same constant problem has a Las Vegas structure with zero amortized costs.
noncomputable example : amortizedCellProbeStructure (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
    (fun _ => Unit) (fun _ => ()) (fun _ _ _ => ()) (fun _ _ _ => ()) (fun _ => 2) (fun _ => 0)
    0 0 true := by
  refine ⟨fun _ => silent, fun n ops => ?_, ?_⟩
  · obtain ⟨a, h⟩ := runOperations_silent ops
    have : expectedProbes silent ops = 0 := by
      rw [expectedProbes, h, tsum_eq_single ((fun _ => 0 : Memory 2 0), 0, a)]
      · simp
      · intro r hr
        rw [PMF.pure_apply]
        split_ifs with h
        · exact absurd h hr
        · exact zero_mul _
    simp [this]
  · simp only [ite_true]
    intro n ops q r hr
    rw [runOperations_silent_query] at hr
    simp_all

-- The logarithm convention: `lg 0 = log₂ 2 = 1`.
example : lg 0 = 1 := by
  simp [lg]

end Cslib.Algorithms.Lean.CellProbe
