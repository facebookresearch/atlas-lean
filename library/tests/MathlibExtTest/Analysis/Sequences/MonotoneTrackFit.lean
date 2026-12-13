/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.MonotoneTrackFit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Monotone plateaus and sharp track-fitting examples -/

open Real Set Finset Filter Topology

namespace MonotoneTrackFitTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.1, Exercise 2.1.13, p. 59, https://www.jirka.org/ra/.
-- In either direction the limiting value and the attained value enclose the whole tail.
example (x : ℕ → ℝ) (k : ℕ) (hx : Tendsto x atTop (𝓝 (x k))) (hm : Monotone x ∨ Antitone x) :
    ∀ n ≥ k, x n = x k := by
  intro n hn; rcases hm with hi | hd
  · exact le_antisymm (hi.ge_of_tendsto hx n) (hi hn)
  · exact le_antisymm (hd hn) (hd.le_of_tendsto hx n)

private def x : ℕ → ℝ | 0 => 9 | 1 => 6 | 2 => 0 | _ => 10
private def w (i : ℕ) : ℝ := if i = 1 then 2 else 1
private lemma pw (i : ℕ) : 0 < w i := by dsimp [w]; split_ifs <;> norm_num
private lemma cap (i : ℕ) : x i ≤ 10 := by rcases i with _ | (_ | (_ | i)) <;> norm_num [x]
private lemma tail {i : ℕ} (hi : 3 ≤ i) : x i = 10 := by
  rcases i with _ | (_ | (_ | i)) <;> norm_num [x] at *

-- The first three terms are 9,6,0, with weights 1,2,1. The optimal two-track scale is 1,
-- as at that scale the first two bands touch at 8; the third term can use its own track.
private lemma two (r : ℝ) (hr : 0 ≤ r) :
    HasMonotoneTrackFit (fun i ↦ x i - r*w i) (fun i ↦ x i + r*w i) 2 ↔ 1 ≤ r := by
  have hl (i : ℕ) : x i - r*w i ≤ x i + r*w i := by linarith [mul_nonneg hr (pw i).le]
  rw [hasMonotoneTrackFit_iff _ _ hl]; constructor
  · intro H; obtain ⟨i,hi⟩ := H (fun i ↦ i.val) (fun _ _ h ↦ h)
    fin_cases i <;> norm_num [x,w,Fin.castSucc,Fin.succ] at hi <;> linarith
  · intro h a ha
    by_cases ht : 3 ≤ a 2
    · refine ⟨1,?_⟩; change x (a 1) - r*w (a 1) ≤ x (a 2) + r*w (a 2)
      rw [tail ht]; linarith [cap (a 1), mul_nonneg hr (pw (a 1)).le, mul_nonneg hr (pw (a 2)).le]
    · have h₁ := ha (by decide : (0 : Fin 3) < 1); have h₂ := ha (by decide : (1 : Fin 3) < 2)
      have e₀ : a 0 = 0 := by omega
      have e₁ : a 1 = 1 := by omega
      refine ⟨0,?_⟩; change x (a 0) - r*w (a 0) ≤ x (a 1) + r*w (a 1)
      rw [e₀,e₁]; norm_num [x,w]; linarith

example (r : ℝ) (hr : 0 ≤ r) : HasMonotoneTrackFit (fun i ↦ x i - r*w i)
    (fun i ↦ x i + r*w i) 2 ↔ 1 ≤ r := two r hr

-- Compute the value of the supremum in the least-error theorem, including attainment.
example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ (c : ℕ → Fin 2) (v : ℕ → ℝ),
    (∀ i, |v i - x i| ≤ r*w i) ∧ ∀ i j, i ≤ j → c i = c j → v i ≤ v j} 1 := by
  let score (a : Fin 3 → ℕ) (i : Fin 2) :=
    (x (a i.castSucc) - x (a i.succ)) / (w (a i.castSucc) + w (a i.succ))
  let D := insert (0 : ℝ) {d | ∃ a : Fin 3 → ℕ, StrictMono a ∧
    d = Finset.univ.inf' Finset.univ_nonempty (score a)}
  have H := (hasMonotoneTrackFit_iff (fun i ↦ x i - 1*w i) (fun i ↦ x i + 1*w i)
    (fun i ↦ by linarith [pw i]) 2).mp ((two 1 zero_le_one).mpr le_rfl)
  have hd : (1:ℝ) ∈ upperBounds D := by
    rintro d (rfl | ⟨a,ha,rfl⟩)
    · norm_num
    · obtain ⟨i,h⟩ := H a ha
      apply (inf'_le (score a) (Finset.mem_univ i)).trans
      apply (div_le_iff₀ (add_pos (pw _) (pw _))).mpr; linarith
  have hm : (1:ℝ) ∈ D := by
    refine Or.inr ⟨fun i ↦ i.val, fun _ _ h ↦ h, le_antisymm ?_ ?_⟩
    · apply le_inf'; intro i _; fin_cases i <;> norm_num [score,x,w,Fin.castSucc,Fin.succ]
    · apply (inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans
      norm_num [score,x,w,Fin.castSucc,Fin.succ]
  have opt := isLeast_monotoneTrack_error x w pw 1 (show BddAbove D from ⟨1,hd⟩)
  change IsLeast _ (sSup D) at opt
  exact (show IsGreatest D 1 from ⟨hm,hd⟩).csSup_eq ▸ opt

-- k observations alone cannot witness failure of k tracks. For each k this bounded
-- sequence has a strict decreasing prefix of k+1 terms, but all k-point samples fit.
example (k : ℕ) : ∃ y : ℕ → ℝ, (¬ HasMonotoneTrackFit y y k) ∧
    ∀ a : Fin k → ℕ, ∃ c : Fin k → Fin k, ∀ i j, i ≤ j → c i = c j → y (a i) ≤ y (a j) := by
  let y (i : ℕ) : ℝ := -(min i k : ℕ)
  refine ⟨y,?_,fun a ↦ ⟨id,fun i j _ h ↦ by rw [show i = j from h]⟩⟩
  intro H; obtain ⟨i,hi⟩ := (hasMonotoneTrackFit_iff y y (fun _ ↦ le_rfl) k).mp H
    (fun i ↦ i.val) (fun _ _ h ↦ h)
  have h := i.isLt; change -((min i.val k : ℕ):ℝ) ≤ -((min (i.val+1) k : ℕ):ℝ) at hi
  rw [min_eq_left h.le, min_eq_left (by omega)] at hi
  have hh : i.val + 1 ≤ i.val := by exact_mod_cast neg_le_neg_iff.mp hi
  omega

-- Nonconsecutive observations matter: 2,9,1,9,0,9,… has no strictly decreasing triple
-- of consecutive entries, yet the subsequence at 0,2,4 forbids an exact two-track fit.
private def gap : ℕ → ℝ | 0 => 2 | 2 => 1 | 4 => 0 | _ => 9
example : ¬ HasMonotoneTrackFit gap gap 2 := by
  intro h; obtain ⟨i,hi⟩ := (hasMonotoneTrackFit_iff gap gap (fun _ ↦ le_rfl) 2).mp h
    (fun i ↦ 2*i.val) (fun i j hij ↦ by
      change i.val < j.val at hij; change 2*i.val < 2*j.val; omega)
  fin_cases i <;> norm_num [gap,Fin.castSucc,Fin.succ] at hi

-- For a genuine fit, restricting to every triple works even with ties in the fitted data.
example (a : Fin 3 → ℕ) (ha : StrictMono a) : ∃ (c : Fin 3 → Fin 2) (v : Fin 3 → ℝ),
    (∀ i, v i ∈ Icc (x (a i) - w (a i)) (x (a i) + w (a i))) ∧
      ∀ i j, i ≤ j → c i = c j → v i ≤ v j := by
  have he := (two 1 zero_le_one).mpr le_rfl
  simpa only [one_mul] using (hasMonotoneTrackFit_iff_samples _ _
    (fun i ↦ by linarith [pw i]) 2).mp he a ha

-- A one-track optimum can be forced only in the limit. No pair of terms differs by
-- as much as one, yet a uniform radius smaller than one half is impossible.
example : let z (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
    (∀ i j, z i - z j < 1) ∧ ∀ r : ℝ,
      HasMonotoneTrackFit (fun i ↦ z i - r) (fun i ↦ z i + r) 1 ↔ 1/2 ≤ r := by
  intro z
  have hp (i : ℕ) : 0 < z i := by dsimp [z]; positivity
  have hu (i : ℕ) : z i ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (i:ℝ) + 1)).mpr; linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨fun i j ↦ by linarith [hp j,hu i],?_⟩
  intro r; constructor
  · rintro ⟨c,v,hv,hm⟩
    have h0 := (hv 0).1; norm_num [z] at h0
    have H (n : ℕ) : v 0 ≤ z n + r :=
      (hm 0 n (Nat.zero_le _) (Subsingleton.elim _ _)).trans (hv n).2
    have ht : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hc := ge_of_tendsto (ht.add_const r) (Eventually.of_forall H)
    linarith
  · intro hr; refine ⟨fun _ ↦ 0,fun _ ↦ 1/2, fun i ↦ ⟨?_,?_⟩,fun _ _ _ _ ↦ le_rfl⟩ <;>
      linarith [hu i, hp i]

-- Local witnesses suffice even if none is supplied up front as a global fit.
example {l u : ℕ → ℝ} (hb : ∀ n, l n ≤ u n)
    (h : ∀ a : Fin 3 → ℕ, StrictMono a → ∃ t : ℝ, ∀ i, t ∈ Icc (l (a i)) (u (a i))) :
    HasMonotoneTrackFit l u 2 := by
  apply (hasMonotoneTrackFit_iff_samples l u hb 2).mpr; intro a ha
  obtain ⟨t,ht⟩ := h a ha; exact ⟨fun _ ↦ 0, fun _ ↦ t, ht, fun _ _ _ _ ↦ le_rfl⟩

end MonotoneTrackFitTest
