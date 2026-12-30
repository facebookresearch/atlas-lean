/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous concentration for uniform vertex subsets

The fourth moment controls how many subsets deviate from half size on any one of a family of
test sets. All sums and exceptional sets are finite.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

private def delta (U A S : Finset V) : ℝ := 2 * ((S ∩ A).card : ℝ) - (U ∩ A).card

private theorem split_delta (U A : Finset V) (x : V) (hx : x ∉ U) (f : ℝ → ℝ) :
    ∑ S ∈ (insert x U).powerset, f (delta (insert x U) A S) =
      ∑ S ∈ U.powerset, (f (delta U A S - (if x ∈ A then 1 else 0)) +
        f (delta U A S + (if x ∈ A then 1 else 0))) := by
  rw [sum_powerset_insert hx, ← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  have hxs : x ∉ S := fun h ↦ hx (mem_powerset.mp hS h)
  by_cases ha : x ∈ A
  · simp only [delta, ha, ite_true, insert_inter_of_mem, card_insert_of_notMem
      (show x ∉ U ∩ A from fun h ↦ hx (mem_inter.mp h).1), card_insert_of_notMem
      (show x ∉ S ∩ A from fun h ↦ hxs (mem_inter.mp h).1), Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring
  · simp [delta, ha]

private theorem moment_step (U A : Finset V) (x : V) (hx : x ∉ U) :
    let b : ℝ := if x ∈ A then 1 else 0
    let z := delta U A
    (∑ S ∈ (insert x U).powerset, delta (insert x U) A S ^ 2) =
      2 * (∑ S ∈ U.powerset, z S ^ 2) + 2 * b ^ 2 * 2 ^ U.card ∧
    (∑ S ∈ (insert x U).powerset, delta (insert x U) A S ^ 4) =
      2 * (∑ S ∈ U.powerset, z S ^ 4) + 12 * b ^ 2 * (∑ S ∈ U.powerset, z S ^ 2) +
        2 * b ^ 4 * 2 ^ U.card := by
  dsimp only
  constructor
  · rw [split_delta U A x hx (· ^ 2)]
    simp_rw [show ∀ a b : ℝ, (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 by intros; ring]
    simp [sum_add_distrib, ← mul_sum, card_powerset, mul_comm]
  · rw [split_delta U A x hx (· ^ 4)]
    simp_rw [show ∀ a b : ℝ, (a - b) ^ 4 + (a + b) ^ 4 =
      2 * a ^ 4 + 12 * b ^ 2 * a ^ 2 + 2 * b ^ 4 by intros; ring]
    simp [sum_add_distrib, ← mul_sum, card_powerset, mul_comm]

private theorem moments (U A : Finset V) :
    (∑ S ∈ U.powerset, delta U A S ^ 2) = (2 : ℝ) ^ U.card * (U ∩ A).card ∧
    (∑ S ∈ U.powerset, delta U A S ^ 4) = (2 : ℝ) ^ U.card *
      (3 * ((U ∩ A).card : ℝ) ^ 2 - 2 * (U ∩ A).card) := by
  induction U using Finset.induction_on with
  | empty => simp [delta]
  | @insert x U hx ih =>
    obtain ⟨h₂, h₄⟩ := moment_step U A x hx
    rw [h₂, h₄, ih.1, ih.2, card_insert_of_notMem hx, pow_succ]
    by_cases ha : x ∈ A
    · simp only [ha, ite_true, insert_inter_of_mem, card_insert_of_notMem
        (show x ∉ U ∩ A from fun h ↦ hx (mem_inter.mp h).1), Nat.cast_add, Nat.cast_one]
      constructor <;> ring
    · constructor <;> simp [ha] <;> ring

/-- The fourth moment of twice the number of selected elements of a fixed set, centred at the
set's cardinality, summed over all vertex subsets. -/
public theorem sum_fourth_subset_count [Fintype V] (A : Finset V) :
    (∑ S : Finset V, (2 * ((S ∩ A).card : ℝ) - A.card) ^ 4) =
      2 ^ Fintype.card V * (3 * (A.card : ℝ) ^ 2 - 2 * A.card) := by
  simpa [delta] using (moments univ A).2

/-- A sample meets the half-size tolerance `h` on a test set if twice the intersection size
is within `h` of the test set's cardinality. -/
@[expose] public def HalfSizeFits (h : ℕ) (A S : Finset V) : Prop :=
  A.card ≤ 2 * (S ∩ A).card + h ∧ 2 * (S ∩ A).card ≤ A.card + h

open Classical in
/-- Samples failing a half-size tolerance on a single test set. -/
@[expose] public noncomputable def halfSizeFailures [Fintype V] (h : ℕ) (A : Finset V) :
    Finset (Finset V) :=
  univ.filter fun S ↦ ¬ HalfSizeFits h A S

private theorem one_failure_bound [Fintype V] (A : Finset V) (h : ℕ) :
    (halfSizeFailures h A).card * h ^ 4 ≤ 3 * (Fintype.card V) ^ 2 * 2 ^ Fintype.card V := by
  classical
  let B := halfSizeFailures h A
  let z (S : Finset V) := 2 * ((S ∩ A).card : ℝ) - A.card
  have hlow (S) (hS : S ∈ B) : (h : ℝ) ^ 4 ≤ z S ^ 4 := by
    have hnot : ¬ HalfSizeFits h A S := (mem_filter.mp hS).2
    change ¬(_ ∧ _) at hnot
    have hh : (h : ℝ) ≤ |z S| := by
      rcases not_and_or.mp hnot with hn | hn
      · have b : ((2 * (S ∩ A).card + h : ℕ) : ℝ) ≤ A.card := by
          exact_mod_cast (lt_of_not_ge hn).le
        push_cast at b
        exact (show (h : ℝ) ≤ -z S by dsimp [z]; linarith).trans (neg_le_abs _)
      · have b : ((A.card + h : ℕ) : ℝ) ≤ 2 * ((S ∩ A).card : ℝ) := by
          exact_mod_cast (lt_of_not_ge hn).le
        push_cast at b
        exact (show (h : ℝ) ≤ z S by dsimp [z]; linarith).trans (le_abs_self _)
    simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ z S ^ 4 by positivity)] using
      pow_le_pow_left₀ (Nat.cast_nonneg h) hh 4
  have hsum : (B.card : ℝ) * (h : ℝ) ^ 4 ≤ ∑ S : Finset V, z S ^ 4 := calc
    _ = ∑ _ ∈ B, (h : ℝ) ^ 4 := by simp
    _ ≤ ∑ S ∈ B, z S ^ 4 := sum_le_sum hlow
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  rw [show (∑ S : Finset V, z S ^ 4) = _ from sum_fourth_subset_count A] at hsum
  have hA : (A.card : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_univ A) _
  have hbound : (B.card : ℝ) * h ^ 4 ≤ 3 * (Fintype.card V : ℝ) ^ 2 * 2 ^ Fintype.card V := by
    apply hsum.trans
    rw [mul_comm]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) A.card]
  exact_mod_cast hbound

open Classical in
/-- The uniform samples meeting the same half-size tolerance on every member of a finite family. -/
@[expose] public noncomputable def halfSizeSamples [Fintype V] (F : Finset (Finset V)) (h : ℕ) :
    Finset (Finset V) :=
  univ.filter fun S ↦ ∀ A ∈ F, HalfSizeFits h A S

/-- Finite union bound using fourth moments: the samples failing at least one test have
cardinality at most `3 |F| m² 2^m / h⁴`, in denominator-free form. -/
public theorem card_compl_halfSizeSamples_mul [Fintype V] (F : Finset (Finset V)) (h : ℕ) :
    (halfSizeSamples F h)ᶜ.card * h ^ 4 ≤
      F.card * (3 * Fintype.card V ^ 2 * 2 ^ Fintype.card V) := by
  classical
  have sub : (halfSizeSamples F h)ᶜ ⊆ F.biUnion (halfSizeFailures h) := by
    intro S hs
    have hbad : ¬ ∀ A ∈ F, HalfSizeFits h A S := by simpa [halfSizeSamples] using hs
    push Not at hbad
    obtain ⟨A, ha, hfail⟩ := hbad
    exact mem_biUnion.mpr ⟨A, ha, mem_filter.mpr ⟨mem_univ _, hfail⟩⟩
  calc
    _ ≤ (∑ A ∈ F, (halfSizeFailures h A).card) * h ^ 4 :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ _ := by
      rw [sum_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (fun A _ ↦ one_failure_bound A h)

/-- A sufficiently small quartic exceptional count, multiplied by `r`, is bounded by the
number of all samples. -/
public theorem mul_card_halfSizeFailures_le [Fintype V] (F : Finset (Finset V)) {h r : ℕ}
    (hh : 0 < h)
    (hbig : r * F.card * 3 * Fintype.card V ^ 2 ≤ h ^ 4) :
    r * (halfSizeSamples F h)ᶜ.card ≤ 2 ^ Fintype.card V := by
  have hf := card_compl_halfSizeSamples_mul F h
  refine Nat.le_of_mul_le_mul_right (c := h ^ 4) ?_ (by positivity)
  calc
    _ ≤ r * (F.card * (3 * Fintype.card V ^ 2 * 2 ^ Fintype.card V)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hf
    _ = 2 ^ Fintype.card V * (r * F.card * 3 * Fintype.card V ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbig

/-- With linearly many test sets and any fixed positive relative tolerance, the fraction that
fail any test tends to zero. The ambient vertex set has size `2n`, there are at most `C n`
tests, and the tolerance is `⌊n/L⌋`. -/
public theorem eventually_few_halfSizeFailures (C L r : ℕ) (hL : 0 < L) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Finset (Finset (Fin (2 * n)))), F.card ≤ C * n →
      r * (halfSizeSamples F (n / L))ᶜ.card ≤ 2 ^ (2 * n) := by
  refine ⟨max L (12 * r * C * (2 * L) ^ 4), ?_⟩
  intro n hn F hF
  let h := n / L
  have hh : 0 < h := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hnpos : 0 < n := by omega
  have hnh : n ≤ 2 * L * h := by
    have h₁ := Nat.lt_mul_div_succ n hL
    change n < L * (h + 1) at h₁
    have h₂ := Nat.mul_le_mul_left L (show h + 1 ≤ 2 * h by omega)
    nlinarith only [h₁, h₂]
  have hpow := Nat.pow_le_pow_left hnh 4
  rw [mul_pow] at hpow
  have base : 12 * r * C * n ^ 3 ≤ h ^ 4 := by
    refine Nat.le_of_mul_le_mul_right (c := n) ?_ hnpos
    calc
      _ = 12 * r * C * n ^ 4 := by ring
      _ ≤ 12 * r * C * ((2 * L) ^ 4 * h ^ 4) := Nat.mul_le_mul_left _ hpow
      _ = (12 * r * C * (2 * L) ^ 4) * h ^ 4 := by ring
      _ ≤ n * h ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := mul_comm ..
  conv_rhs => rw [← Fintype.card_fin (2 * n)]
  apply mul_card_halfSizeFailures_le F hh
  rw [Fintype.card_fin]
  calc
    r * F.card * 3 * (2 * n) ^ 2 ≤ r * (C * n) * 3 * (2 * n) ^ 2 := by gcongr
    _ = 12 * r * C * n ^ 3 := by ring
    _ ≤ _ := base

end Finset
