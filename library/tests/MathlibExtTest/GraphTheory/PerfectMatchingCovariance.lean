/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PerfectMatchingCovariance
import Mathlib.Tactic.NormNum

open EndpointMapMultigraph Matrix Finset

-- Two labelled parallel edges between two vertices. Each singleton is a perfect matching.
private abbrev a : Bool → Bool := fun _ ↦ false
private abbrev b : Bool → Bool := fun _ ↦ true
private abbrev Ω := {M : Finset Bool // IsLabelledPerfectMatching a b M}

private def atom (e : Bool) : Ω := ⟨{e}, isLabelledPerfectMatching_iff.mpr fun v ↦ by
  cases v <;> simp [degreeWithin, a, b]⟩

open Classical in
private noncomputable def marginal (p : Ω → ℝ) (e : Bool) :=
  ∑ M, p M * labelledEdgeIndicator M.val e

open Classical in
private noncomputable def cov (p : Ω → ℝ) :=
  let z (M : Ω) (e : {e // 0 < marginal p e}) :=
    (labelledEdgeIndicator M.val e.val - marginal p e.val) / Real.sqrt (marginal p e.val)
  ∑ M, p M • Matrix.vecMulVec (z M) (z M)

open Classical in
private theorem trace_eq (p : Ω → ℝ) (hp : ∀ M, 0 ≤ p M) (h : ∑ M, p M = 1) :
    (cov p).trace = Nat.card {e // 0 < marginal p e} - (1 : ℝ) := by
  classical
  have ht := (labelledPerfectMatching_covariance_trace a b (fun _ ↦ Bool.false_ne_true)
    (m := 1) (by decide) p hp h).2
  simp only [Nat.cast_one] at ht
  rw [Nat.card_eq_fintype_card]
  convert! ht using 1

-- The point mass sees only one of the labels, so the covariance has trace zero.
example : let p : Ω → ℝ := fun M ↦ if M.val = {false} then 1 else 0
    (cov p).trace = 0 := by
  classical
  intro p
  have hp (M : Ω) : p M = if M = atom false then 1 else 0 := by simp [p, atom, Subtype.ext_iff]
  have hsum : ∑ M, p M = 1 := by simp [hp]
  have hm (e : Bool) : marginal p e = labelledEdgeIndicator {false} e := by
    rw [marginal, sum_eq_single (atom false)]
    · simp [hp, atom]
    · intro j _ hj; simp [hp, hj]
    · simp
  have eqv : {e // 0 < marginal p e} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨false, by simp [hm]⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        cases e with
        | false => rfl
        | true => rw [hm] at he; simp at he
      right_inv := fun _ ↦ rfl }
  rw [trace_eq p (fun M ↦ by rw [hp]; split <;> norm_num) hsum, Nat.card_congr eqv]
  norm_num

-- Equal mass on the two matchings gives two positive coordinates and trace one, not zero.
open Classical in
example : let p (M : Ω) : ℝ := (if M = atom false then 1 / 2 else 0) +
      (if M = atom true then 1 / 2 else 0)
    (cov p).trace = 1 := by
  classical
  intro p
  have hp (M : Ω) : 0 ≤ p M := by dsimp [p]; split_ifs <;> norm_num
  have hsum : ∑ M, p M = 1 := by simp [p, sum_add_distrib]; norm_num
  have hm (e : Bool) : 0 < marginal p e := by
    have hi : labelledEdgeIndicator (atom e).val e = 1 := by simp [atom]
    have hpos : 0 < p (atom e) := by
      cases e <;> norm_num [p, atom, Subtype.ext_iff]
    apply lt_of_lt_of_le (show 0 < p (atom e) * labelledEdgeIndicator (atom e).val e by simpa [hi])
    exact single_le_sum (f := fun j : Ω ↦ p j * labelledEdgeIndicator j.val e)
      (fun j _ ↦ mul_nonneg (hp j) (by by_cases h : e ∈ j.val <;> simp [h])) (mem_univ (atom e))
  let eqv : {e // 0 < marginal p e} ≃ Bool :=
    ⟨Subtype.val, fun e ↦ ⟨e, hm e⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [trace_eq p hp hsum, Nat.card_congr eqv]
  norm_num
