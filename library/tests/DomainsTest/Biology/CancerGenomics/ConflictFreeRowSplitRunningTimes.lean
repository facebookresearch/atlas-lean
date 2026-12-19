/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ConflictFreeRowSplitRunningTimes

/-! Runs of the two conflict-free row split programs on matrices with no rows: the program from a
branching writes the split with no rows, and the program from a split writes the one column
support, the empty one, with its representative column `0` and no parent. Both runs check that
the programs halt on the special cases before their general part. -/

namespace DomainsTest.Biology.CancerGenomics.ConflictFreeRowSplitRunningTimes

open Cslib.Computability.RealExpRAM Prog WantedExt.Biology.ConflictFreeRowSplitsWanted

/-- With `m = 0` rows, the program from a branching halts after `8` instructions with the row
count `0` at cell `0`, the encoding of the split with no rows. -/
example (inp : ℕ → ℝ) (h64 : inp 64 = 0) :
    ∃ t out, run prog1.toCode t 0 inp = some out ∧ t ≤ 8 ∧ out 0 = 0 := by
  have h : Spec prog1 inp 7 (fun out => out 0 = 0) := by
    unfold prog1
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + (1 + (1 + (0 + 1)))))) ≤ 7)
      (fun _ h => h)
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₁ e₁ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₂ e₂ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₃ e₃ => ?_
    refine Spec.seq (Spec.read (n := 64) (Q := (· = _)) (by subst e₃; simp) rfl)
      fun m₄ e₄ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₅ e₅ => ?_
    refine Spec.seq (Spec.read (n := 65) (Q := (· = _)) (by subst e₅; simp) rfl)
      fun m₆ e₆ => ?_
    subst e₆ e₅ e₄ e₃ e₂ e₁
    refine Spec.ite_neg (by simp [h64]) (Spec.skip ?_)
    simp
  obtain ⟨out, c, hex, hc, hq⟩ := h
  exact ⟨c + 1, out, Exec.run_toCode hex, by omega, hq⟩

/-- With `m = 0` rows and `n = 1` column, the program from a split halts after `13`
instructions with `1` at cell `0`, `0` at cell `1` and `0` at cell `2`: the encoding of the
branching on the one column support, the empty one, with representative column `0` and no
parent. -/
example (inp : ℕ → ℝ) (h64 : inp 64 = 0) (h65 : inp 65 = 1) :
    ∃ t out, run prog2.toCode t 0 inp = some out ∧ t ≤ 13 ∧
      out 0 = 1 ∧ out 1 = 0 ∧ out 2 = 0 := by
  have h : Spec prog2 inp 12 (fun out => out 0 = 1 ∧ out 1 = 0 ∧ out 2 = 0) := by
    unfold prog2
    refine Spec.mono ?_
      (by norm_num : 1 + (1 + (1 + (1 + (1 + (1 + ((1 + (1 + 1)) + 1 + 2)))))) ≤ 12)
      (fun _ h => h)
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₁ e₁ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₂ e₂ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₃ e₃ => ?_
    refine Spec.seq (Spec.read (n := 64) (Q := (· = _)) (by subst e₃; simp) rfl)
      fun m₄ e₄ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun m₅ e₅ => ?_
    refine Spec.seq (Spec.read (n := 65) (Q := (· = _)) (by subst e₅; simp) rfl)
      fun m₆ e₆ => ?_
    subst e₆ e₅ e₄ e₃ e₂ e₁
    refine Spec.ite_pos (by simp [h65])
      (Spec.ite_neg (by simp [h64]) ?_)
    refine Spec.mono (C := 1 + (1 + 1)) ?_ (by norm_num) (fun _ h => h)
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun n₁ f₁ => ?_
    refine Spec.seq (Spec.literal (Q := (· = _)) rfl) fun n₂ f₂ => ?_
    refine Spec.literal ?_
    subst f₂ f₁
    simp
  obtain ⟨out, c, hex, hc, hq⟩ := h
  exact ⟨c + 1, out, Exec.run_toCode hex, by omega, hq⟩

end DomainsTest.Biology.CancerGenomics.ConflictFreeRowSplitRunningTimes
