/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Geometry.IntervalPiercingRadius
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Cross bounds and sharp interval piercing examples -/

open Set Real

namespace IntervalPiercingRadiusTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.3, Exercise 1.3.5(a,b), p. 39, https://www.jirka.org/ra/.
-- The cross inequality gives the one-sided bounds needed for the real supremum and infimum.
example {ι : Type*} [Nonempty ι] (f g : ι → ℝ) (h : ∀ i j, f i ≤ g j) :
    (⨆ i, f i) ≤ ⨅ j, g j := ciSup_le fun i ↦ le_ciInf (h i)

-- The same nonconstant function on both sides makes pointwise comparison insufficient.
example : ∃ f g : Bool → ℝ, (∀ i, f i ≤ g i) ∧ (⨅ j, g j) < ⨆ i, f i := by
  let f (i : Bool) : ℝ := if i then 1 else 0
  refine ⟨f, f, fun _ ↦ le_rfl, ?_⟩
  exact (ciInf_le (Finite.bddBelow_range f) false).trans_lt
    ((show f false < f true by norm_num [f]).trans_le (le_ciSup (Finite.bddAbove_range f) true))

private def l : Fin 3 → ℝ := ![0, 5, 11]
private def u : Fin 3 → ℝ := ![2, 7, 12]

private lemma threshold (r : ℝ) : CanPierce l u 2 r ↔ 3/2 ≤ r := by
  constructor
  · intro h; by_contra! hr
    apply (canPierce_iff_no_separated_chain l u 2 r).mp h
    refine ⟨id, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [l,u] <;> linarith
  · intro hr
    refine ⟨{7/2, 11}, (Finset.card_insert_le ..).trans_eq (by simp), fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨7/2, by simp, by norm_num [l,u]; constructor <;> linarith⟩
    · exact ⟨7/2, by simp, by norm_num [l,u]; constructor <;> linarith⟩
    · exact ⟨11, by simp, by norm_num [l,u]; constructor <;> linarith⟩

-- Two centers suffice precisely at half the smaller adjacent gap, including equality.
example (r : ℝ) : (∀ f : Fin 3 → Fin 3, CanPierce (l ∘ f) (u ∘ f) 2 r) ↔ 3/2 ≤ r :=
  (canPierce_iff_subfamilies l u 2 r).symm.trans (threshold r)

-- All three-point tests may be necessary: two original intervals can always be hit,
-- but the three unexpanded intervals above cannot be hit by just two centers.
example : (∀ f : Fin 2 → Fin 3, CanPierce (l ∘ f) (u ∘ f) 2 0) ∧ ¬ CanPierce l u 2 0 := by
  have hle (i : Fin 3) : l i ≤ u i := by fin_cases i <;> norm_num [l,u]
  refine ⟨fun f ↦ ⟨{l (f 0), l (f 1)}, (Finset.card_insert_le ..).trans_eq (by simp), ?_⟩,
    fun h ↦ (by norm_num : ¬ (3/2 : ℝ) ≤ 0) ((threshold 0).mp h)⟩
  intro i; refine ⟨l (f i), ?_, by simpa using hle (f i)⟩
  fin_cases i <;> simp

-- The singleton intervals at every t in (0,2) have least one-center radius 1. No pair
-- has gap 2 and the right endpoints have no minimum.
private abbrev J := Ioo (0 : ℝ) 2

example : IsLeast {r : ℝ | 0 ≤ r ∧ CanPierce (fun i : J ↦ (i : ℝ)) (fun i ↦ (i : ℝ)) 1 r} 1 := by
  let D := insert (0 : ℝ) {q | ∃ f : Fin 2 → J, ∀ i j, i < j → q ≤ (f j : ℝ) - f i}
  have hu : (2 : ℝ) ∈ upperBounds D := by
    rintro q (rfl | ⟨f, hf⟩)
    · norm_num
    · linarith [hf 0 1 (by decide), (f 0).2.1, (f 1).2.2]
  have hs : sSup D = 2 := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0,Or.inl rfl⟩ (fun _ h ↦ hu h)
    intro t ht
    let e := min (1/2 : ℝ) ((2-t)/4)
    have he : 0 < e := lt_min (by norm_num) (by linarith)
    have he₁ : e ≤ 1/2 := min_le_left ..
    have he₂ : e ≤ (2-t)/4 := min_le_right ..
    let a : J := ⟨e, by constructor <;> linarith⟩
    let b : J := ⟨2-e, by constructor <;> linarith⟩
    refine ⟨(b : ℝ) - a, Or.inr ⟨![a,b], fun i j hij ↦ ?_⟩, by dsimp [a,b]; linarith⟩
    fin_cases i <;> fin_cases j <;> norm_num at hij; norm_num
  have H := isLeast_interval_piercing_radius (fun i : J ↦ (i : ℝ)) (fun i ↦ (i : ℝ)) 1
    (show BddAbove D from ⟨2,hu⟩)
  change IsLeast _ (sSup D / 2) at H
  simpa [hs] using H

-- No lower bound on the right endpoints is assumed. Singletons farther and farther to
-- the left defeat every finite number of centers at every finite enlargement.
example (k : ℕ) (r : ℝ) : ¬ CanPierce (fun n : ℕ ↦ -(n : ℝ)) (fun n ↦ -(n : ℝ)) k r := by
  intro h
  apply (canPierce_iff_no_separated_chain _ _ k r).mp h
  obtain ⟨m, hm⟩ := exists_nat_gt (2*r)
  refine ⟨fun i ↦ m * (k - i.val), fun i j hij ↦ ?_⟩
  have hi : i.val ≤ k := by omega
  have hj : j.val ≤ k := by omega
  have h₁ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_sub hj]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m)]

-- Repeating an index detects an empty interval, even if the point budget is very large.
example (r : ℝ) : CanPierce (fun _ : Unit ↦ 2) (fun _ ↦ 0) 100 r ↔ 1 ≤ r := by
  constructor
  · intro h; by_contra! hr
    exact (canPierce_iff_no_separated_chain _ _ 100 r).mp h
      ⟨fun _ ↦ (), fun _ _ _ ↦ by linarith⟩
  · intro hr
    exact ⟨{1}, by simp, fun _ ↦ ⟨1, by simp, by constructor <;> linarith⟩⟩

end IntervalPiercingRadiusTest
