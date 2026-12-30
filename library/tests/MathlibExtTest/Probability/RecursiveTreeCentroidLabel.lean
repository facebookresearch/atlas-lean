/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecursiveTreeCentroidLabel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-! # Centroid census on six and seven vertices -/

open Finset Function
open MathlibExt.Probability.RecursiveTreeCentroidLabel
namespace MathlibExtTest.RecursiveTreeCentroidLabel

-- Enumerate genuine parent tables, using each available earlier vertex exactly once
-- for each last-parent choice. No probability formula is used by this enumeration.
private def all : (n : ℕ) → Finset (History n)
  | 0 => {fun i ↦ i.elim0}
  | n + 1 => (univ ×ˢ all n).map
      (Fin.snocEquiv (fun i : Fin (n + 1) ↦ Fin (i.val + 1))).toEmbedding

private lemma exhaustive (n : ℕ) : all n = univ := by
  induction n with
  | zero =>
    ext t; simp only [all, mem_singleton, mem_univ, iff_true]
    exact Subsingleton.elim ..
  | succ n ih =>
    rw [all, ih, univ_product_univ]; ext t; simp only [mem_map, mem_univ, true_and, iff_true]
    exact (Fin.snocEquiv (fun i : Fin (n + 1) ↦ Fin (i.val + 1))).surjective t

private def compute {n} (t : History n) :=
  ((range (n + 1)).filter (fun a ↦ n + 1 < 2 * (subtree t a).card)).sup id + 1

private def tied {n} (t : History n) :=
  ((range (n + 1)).filter (fun a ↦ 2 * (subtree t a).card = n + 1)).Nonempty

private instance instDecidableTied {n} (t : History n) : Decidable (tied t) := by
  unfold tied; infer_instance

example {n} (t : History n) : compute t = label t := (majority_label t).symm

-- This independently evaluated tie test means that two different vertices actually
-- satisfy the deletion-component definition, not just that a half-size branch was seen.
example {n} (t : History n) : tied t ↔ centroidCount t = 2 := by
  rw [centroid_count]; unfold tied; split_ifs <;> simp_all

private def atom (n k : ℕ) := ((all n).filter (fun t ↦ compute t = k)).card
private def ties (n : ℕ) := ((all n).filter tied).card

example : (all 5).card = 120 ∧ (all 6).card = 720 := by decide +kernel
example : (List.range 6).map (fun a ↦ atom 5 (a + 1)) = [66, 42, 12, 0, 0, 0] := by
  decide +kernel
example : (List.range 7).map (fun a ↦ atom 6 (a + 1)) = [276, 276, 132, 36, 0, 0, 0] := by
  decide +kernel
example : ties 5 = 60 ∧ ties 6 = 0 := by decide +kernel

example : probability (fun t : History 5 ↦ centroidCount t = 2) = 1 / 2 := by
  convert (tie_law 2).2 using 1; norm_num
example : meanLabel 5 = 31 / 20 := by rw [mean_law.1]; norm_num
example : meanLabel 6 = 19 / 10 := by rw [mean_law.1]; norm_num

end MathlibExtTest.RecursiveTreeCentroidLabel
