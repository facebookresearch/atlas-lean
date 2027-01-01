/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.SampledCentres
public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterScore
import Mathlib.Tactic.Linarith

/-!
# A common reservoir deletion for the outer graph scores

A large endpoint discrepancy and uniformly bounded steps yield a square-root number of centres.
Success of the augmentation event at each index is then combined with the exact graph formula
for the error of an outer step.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

open Classical in
/-- Assume the expected graph scores have endpoint rise at least `68η n√n`; successive vertex
sets exchange one vertex and their reference degrees change by at most 65. If
`24000 √m ≤ η√n`, `1010 ≤ η√n`, and each index succeeds for at least a quarter of the deletions,
a common `m`-deletion admits at least `(η/400)√n` successful indices whose actual scores
increase by at least `n/100`. -/
public theorem graph_common_centres {n m t z : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (W : ℕ → Finset (Fin n)) (a : ℕ → ℝ) (ok : Finset (Fin n) → ℕ → Prop)
    (hn : 0 < n) (hm : 0 < m) (hmU : m < U.card) (ht : t ≤ n) (hz : z ≤ n) {η : ℝ}
    (hbig : 1010 ≤ η * Real.sqrt n) (hsmall : 24000 * Real.sqrt m ≤ η * Real.sqrt n)
    (hw : ∀ i < t, |a (i + 1) - a i| ≤ 65 ∧ ∃ u v : Fin n, ∃ C : Finset (Fin n),
      u ∉ C ∧ v ∉ C ∧ W i = insert u C ∧ W (i + 1) = insert v C)
    (hgood : ∀ i ≤ t, (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter (ok · i)).card)
    (hspan : let α := 1 - (m : ℝ) / U.card
      68 * η * Real.sqrt n * n ≤ outerScore G (W t) U α z (a t) - outerScore G (W 0) U α z (a 0)) :
    ∃ D ∈ U.powersetCard m, ∃ J ⊆ range (t + 1), η / 400 * Real.sqrt n ≤ J.card ∧
      (∀ i ∈ J, ok D i) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → outerScore G (W i) (U \ D) 1 z (a i) +
        n / 100 ≤ outerScore G (W j) (U \ D) 1 z (a j) := by
  let α := 1 - (m : ℝ)/U.card
  let p i := outerScore G (W i) U α z (a i)
  let q D i := outerScore G (W i) (U \ D) 1 z (a i)
  have hu : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (hm.trans hmU)
  have hα : 0 ≤ α := sub_nonneg.mpr ((div_le_one hu).mpr (Nat.cast_le.mpr hmU.le))
  have hα' : α ≤ 1 := sub_le_self _ (by positivity)
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : ∀ i : ℕ, ∃ u v : Fin n, ∃ C : Finset (Fin n), i < t → u ∉ C ∧ v ∉ C ∧
      W i = insert u C ∧ W (i+1) = insert v C := by
    intro i
    by_cases hi : i < t
    · obtain ⟨u,v,C,h⟩ := (hw i hi).2
      exact ⟨u,v,C,fun _ => h⟩
    · exact ⟨⟨0,hn⟩,⟨0,hn⟩,∅,fun h => (hi h).elim⟩
  choose u v C h using hh
  let w i x := (petalWeight G {v i} {u i} x : ℝ)
  have hstep (i : ℕ) (hi : i < t) : p (i+1)-p i ≤ 67*n := by
    obtain ⟨hx,hy,h₁,h₂⟩ := h i hi
    dsimp only [p]
    rw [h₁,h₂]
    have hh := outer_score_step_le G (C i) U (u i) (v i) hx hy hα hα' (k := 65) (z := z)
      (by exact_mod_cast (hw i hi).1)
    push_cast at hh
    linarith only [hh, (Nat.cast_le.mpr hz : (z : ℝ) ≤ n)]
  change 68*η*Real.sqrt n*n ≤ p t-p 0 at hspan
  have h₁ := mul_le_mul_of_nonneg_right hbig hnr.le
  obtain ⟨I,hI,_,_,hsep,hnum⟩ := separated_switches p t (show 0 ≤ 67*(n : ℝ) by positivity) hnr
    (by linarith only [h₁,hspan,hnr])
  have hzero : (∑ i ∈ range t, if 67*(n:ℝ) < p (i+1)-p i then p (i+1)-p i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [ite_eq_right (not_lt.mpr (hstep i (mem_range.mp hi)))]
  rw [hzero,add_zero] at hnum
  have hsz : η * Real.sqrt n ≤ I.card := by
    apply le_of_mul_le_mul_right (a := (n : ℝ)) _ hnr
    linarith only [hnum,hspan]
  have hIbig : 1010 ≤ I.card := by exact_mod_cast hbig.trans hsz
  have hcost : 24000 * t * Real.sqrt m ≤ I.card * (n : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right (hsmall.trans hsz) hnr.le
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht)
      (Real.sqrt_nonneg (m : ℝ))
    linarith only [h₁,h₂]
  have hw' (i : ℕ) (_ : i < t) (x : Fin n) (_ : x ∈ U) : |w i x| ≤ 1 := by
    dsimp only [w,petalWeight]
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
    have h₁ := card_filter_le ({u i} : Finset (Fin n)) (G.Adj x)
    have h₂ := card_filter_le ({v i} : Finset (Fin n)) (G.Adj x)
    rw [card_singleton] at h₁ h₂
    have h₃ : ((({u i} : Finset (Fin n)).filter (G.Adj x)).card : ℝ) ≤ 1 := by exact_mod_cast h₁
    have h₄ : ((({v i} : Finset (Fin n)).filter (G.Adj x)).card : ℝ) ≤ 1 := by exact_mod_cast h₂
    constructor <;> linarith only [h₃,h₄,
      Nat.cast_nonneg (α := ℝ) ((({u i} : Finset (Fin n)).filter (G.Adj x)).card),
      Nat.cast_nonneg (α := ℝ) ((({v i} : Finset (Fin n)).filter (G.Adj x)).card)]
  obtain ⟨D,hD,J,hJ,hJc,hj,hact⟩ := sampled_separated_centres U t I p q w ok hm hmU hnr hI hIbig
    hcost hw' hsep (fun i hi => hgood i (Nat.le_of_lt_succ (mem_range.mp (hI hi)))) (by
      intro D hD i hi
      obtain ⟨hx,hy,h₁,h₂⟩ := h i hi
      have hadj := outer_score_error G (C i) U D (u i) (v i) hx hy (mem_powersetCard.mp hD).1 m z
        (a i) (a (i+1))
      dsimp only [p,q,w]
      rw [h₁,h₂,hadj]
      exact sub_le_sub_left (le_abs_self _) _)
  have h' : (I.card : ℝ) ≤ 400 * J.card := by exact_mod_cast hJc
  exact ⟨D,hD,J,hJ.trans hI,by linarith only [hsz,h'],hj,hact⟩

end MathlibExt.GraphTheory.RamseyInducedSizes
