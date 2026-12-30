/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Field

/-!
# Descending through common denominators with occasional fillers

At stage `u` reserve `u/10⁶` of the scaled remainder for future corrections. The lower
bound on the excess survives every step. Until the first skipped filler we count the
fillers already taken. From the first skip on, we bound the excess by tracking the
distance to the next opportunity. Both bounds are carried alongside integrality in
`odd_descent`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

/-- A filler is offered at each index at most `t` congruent to 15 modulo 30. -/
def Offer (t u : ℕ) : Prop := u ≤ t ∧ u % 30 = 15

private def Budget (t u : ℕ) (x : ℚ) : Prop :=
  1 / 4 < x - u / 1000000 ∧
    (x + (↑((t + 15) / 30 : ℕ) : ℚ) / 4 ≤ t / 1000 + (↑((min u t + 15) / 30 : ℕ) : ℚ) / 4 ∨
      u ≤ t ∧ x - u / 1000000 ≤ 3 / 4 + (30 - (↑((u + 15) % 30 : ℕ) : ℚ)) / 1000000)

variable {t u : ℕ} {x c : ℚ}

private lemma budget_start (ht : 10000 ≤ t) {r : ℚ} (hl : 1 / 2000 ≤ r)
    (hh : r ≤ 1 / 1000) : Budget t (100 * t) (t * r) := by
  have ht' : (10000 : ℚ) ≤ t := by exact_mod_cast ht
  refine ⟨?_, Or.inl ?_⟩
  · push_cast
    linarith only [ht', mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t)]
  · rw [min_eq_right (by omega : t ≤ 100 * t)]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg t)]

private lemma budget_finish (ht : 10000 ≤ t) (h : Budget t 1 x) : 0 < x ∧ x < 1 := by
  have ht' : (10000 : ℚ) ≤ t := by exact_mod_cast ht
  have hcount : (t : ℚ) ≤ 30 * (↑((t + 15) / 30 : ℕ) : ℚ) + 29 := by
    exact_mod_cast (show t ≤ 30 * ((t + 15) / 30) + 29 by omega)
  obtain ⟨hl, hh | ⟨_, hh⟩⟩ := h
  · rw [min_eq_left (by omega : 1 ≤ t)] at hh
    norm_num at hl hh
    exfalso
    linarith
  · norm_num at hl hh
    constructor <;> linarith

private lemma budget_ordinary (ho : ¬Offer t (u + 1)) (h : Budget t (u + 1) x)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 1000000) : Budget t u (x - c) := by
  unfold Offer at ho
  obtain ⟨hl, hh⟩ := h
  push_cast at hl
  refine ⟨by linarith only [hl, hc'], ?_⟩
  rcases hh with hh | ⟨hu, hh⟩
  · left
    rw [show (min (u + 1) t + 15) / 30 = (min u t + 15) / 30 by omega] at hh
    linarith only [hh, hc]
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show (u + 1 + 15) % 30 = (u + 15) % 30 + 1 by omega] at hh
    push_cast at hh
    linarith only [hh, hc]

private lemma budget_skip (ho : Offer t (u + 1)) (h : Budget t (u + 1) x)
    (hx : x - (↑(u + 1 : ℕ) : ℚ) / 1000000 ≤ 3 / 4) : Budget t u x := by
  obtain ⟨hu, hm⟩ := ho
  have hl := h.1
  push_cast at hl hx
  refine ⟨by linarith only [hl], Or.inr ⟨by omega, ?_⟩⟩
  rw [show (u + 15) % 30 = 29 by omega]
  push_cast
  linarith only [hx]

private lemma budget_take (ho : Offer t (u + 1)) (h : Budget t (u + 1) x)
    (hx : 3 / 4 < x - (↑(u + 1 : ℕ) : ℚ) / 1000000)
    (hc : 1 / 4 ≤ c) (hc' : c < 1 / 2) : Budget t u (x - c) := by
  obtain ⟨hu, hm⟩ := ho
  push_cast at hx
  refine ⟨by linarith only [hx, hc'], ?_⟩
  rcases h.2 with hh | ⟨_, hh⟩
  · left
    rw [show (min (u + 1) t + 15) / 30 = (min u t + 15) / 30 + 1 by omega] at hh
    push_cast at hh
    linarith only [hh, hc]
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show (u + 1 + 15) % 30 = 0 by omega] at hh
    rw [show (u + 15) % 30 = 29 by omega]
    push_cast at hh ⊢
    linarith only [hh, hc]

/-- Clearing a finite sum of unit fractions by a common multiple gives the integer
sum of the corresponding natural quotients by `Nat.cast_div_charZero`. -/
theorem clear_sum {M : ℕ} {s : Finset ℕ} (h : ∀ n ∈ s, n ∣ M) :
    (M : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) = ↑(∑ n ∈ s, (↑(M / n) : ℤ)) := by
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Int.cast_natCast, Nat.cast_div_charZero (h n hn), mul_one_div]

private lemma drop_level {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (hd : B ∣ A)
    {r : ℚ} {z : ℤ} (hr : (A : ℚ) * r = z) {s : Finset ℕ} (hs : ∀ n ∈ s, n ∣ A)
    (hz : (↑(A / B) : ℤ) ∣ z - ∑ n ∈ s, (↑(A / n) : ℤ)) :
    ∃ w : ℤ, (B : ℚ) * (r - ∑ n ∈ s, (1 : ℚ) / n) = w := by
  obtain ⟨w, hw⟩ := hz
  have hq : 0 < (↑(A / B) : ℚ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd ha hd) hb
  refine ⟨w, mul_left_cancel₀ hq.ne' ?_⟩
  rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd, mul_sub, hr, clear_sum hs]
  have he := congrArg (Int.cast : ℤ → ℚ) hw
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  exact he

private lemma choose_filler {A : ℕ} (ho : Offer t (u + 1))
    {D : ℕ → Prop} (hf : ∃ n, D n ∧ n ∣ A ∧ 2 * t < n ∧ n ≤ 4 * t)
    {r : ℚ} (h : Budget t (u + 1) (t * r)) :
    ∃ s : Finset ℕ, (∀ n ∈ s, D n ∧ n ∣ A) ∧
      Budget t u (t * (r - ∑ n ∈ s, (1 : ℚ) / n)) := by
  rcases le_or_gt (t * r - (↑(u + 1 : ℕ) : ℚ) / 1000000) (3 / 4) with hx | hx
  · refine ⟨∅, by simp, ?_⟩
    simpa using budget_skip ho h hx
  obtain ⟨n, hn, hd, hl, hh⟩ := hf
  have hn' : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' : 2 * (t : ℚ) < n := by exact_mod_cast hl
  have hh' : (n : ℚ) ≤ 4 * t := by exact_mod_cast hh
  refine ⟨{n}, by simpa using And.intro hn hd, ?_⟩
  rw [sum_singleton, mul_sub, mul_one_div]
  apply budget_take ho h hx
  · exact (le_div_iff₀ hn').mpr (by linarith only [hh'])
  · exact (div_lt_iff₀ hn').mpr (by linarith only [hl'])

/-- Suppose `t ≥ 10000`, `M` is a chain of positive common multiples ordered by divisibility,
and the stages have disjoint pools `D`. Assume the following on stages 2 through `100t`.
At each offer the modulus stays fixed and the pool contains a divisor in `(2t,4t]`.
At other stages a finite subset of divisors in the pool can correct each integer
numerator modulo the step quotient for scaled cost at most `10⁻⁶`.

For any `R ∈ [1/2000,1/1000]` cleared by `M (100*t)`, there is a finite selection from
stages `2` through `100*t` leaving a remainder in `(0,1/t)` cleared by `M 1`. -/
theorem odd_descent (ht : 10000 ≤ t) (M : ℕ → ℕ) (D : ℕ → ℕ → Prop)
    (hM : ∀ u, 0 < M u) (hd : ∀ u, M u ∣ M (u + 1))
    (hdist : ∀ u v n, D u n → D v n → u = v)
    (hfill : ∀ u, 1 ≤ u → u < 100 * t → Offer t (u + 1) →
      M (u + 1) = M u ∧ ∃ n, D (u + 1) n ∧ n ∣ M u ∧ 2 * t < n ∧ n ≤ 4 * t)
    (hcorr : ∀ u, 1 ≤ u → u < 100 * t → ¬Offer t (u + 1) → ∀ z : ℤ,
      ∃ s : Finset ℕ, (∀ n ∈ s, D (u + 1) n ∧ n ∣ M (u + 1)) ∧
        ((↑(M (u + 1) / M u) : ℤ) ∣ z - ∑ n ∈ s, (↑(M (u + 1) / n) : ℤ)) ∧
        (t : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) ≤ 1 / 1000000)
    {R : ℚ} (hlo : 1 / 2000 ≤ R) (hhi : R ≤ 1 / 1000)
    (hR : ∃ z : ℤ, (M (100 * t) : ℚ) * R = z) :
    ∃ s : Finset ℕ, (∀ n ∈ s, ∃ v, 1 < v ∧ v ≤ 100 * t ∧ D v n) ∧
      (∃ z : ℤ, (M 1 : ℚ) * (R - ∑ n ∈ s, (1 : ℚ) / n) = z) ∧
      0 < R - ∑ n ∈ s, (1 : ℚ) / n ∧ (t : ℚ) * (R - ∑ n ∈ s, (1 : ℚ) / n) < 1 := by
  have run (u : ℕ) (hu : 1 ≤ u) : u ≤ 100 * t → ∀ r : ℚ, Budget t u (t * r) →
      (∃ z : ℤ, (M u : ℚ) * r = z) →
      ∃ s : Finset ℕ, (∀ n ∈ s, ∃ v, 1 < v ∧ v ≤ u ∧ D v n) ∧
        (∃ z : ℤ, (M 1 : ℚ) * (r - ∑ n ∈ s, (1 : ℚ) / n) = z) ∧
        0 < r - ∑ n ∈ s, (1 : ℚ) / n ∧ (t : ℚ) * (r - ∑ n ∈ s, (1 : ℚ) / n) < 1 := by
    induction u, hu using Nat.le_induction with
    | base =>
      intro _ r h hr
      obtain ⟨hl, hh⟩ := budget_finish ht h
      refine ⟨∅, by simp, ?_⟩
      simpa using And.intro hr (And.intro (pos_of_mul_pos_right hl (Nat.cast_nonneg t)) hh)
    | succ u hu ih =>
      rintro hu' r h ⟨z, hz⟩
      have step : ∃ a : Finset ℕ, (∀ n ∈ a, D (u + 1) n ∧ n ∣ M (u + 1)) ∧
          ((↑(M (u + 1) / M u) : ℤ) ∣ z - ∑ n ∈ a, (↑(M (u + 1) / n) : ℤ)) ∧
          Budget t u (t * (r - ∑ n ∈ a, (1 : ℚ) / n)) := by
        by_cases ho : Offer t (u + 1)
        · obtain ⟨he, hf⟩ := hfill u hu hu' ho
          obtain ⟨a, ha, hb⟩ := choose_filler ho hf h
          refine ⟨a, he.symm ▸ ha, ?_, hb⟩
          rw [he, Nat.div_self (hM u), Nat.cast_one]
          exact one_dvd _
        · obtain ⟨a, ha, hq, hc⟩ := hcorr u hu hu' ho z
          refine ⟨a, ha, hq, ?_⟩
          rw [mul_sub]
          exact budget_ordinary ho h (by positivity) hc
      obtain ⟨a, ha, hq, hb⟩ := step
      have hn := drop_level (hM _) (hM _) (hd u) hz (fun n hna => (ha n hna).2) hq
      obtain ⟨s, hs, hs'⟩ := ih (by omega) _ hb hn
      have hdis : Disjoint a s := by
        refine disjoint_left.mpr fun n hna hns => ?_
        obtain ⟨v, _, hv, hvn⟩ := hs n hns
        have := hdist _ _ _ (ha n hna).1 hvn
        omega
      refine ⟨a ∪ s, ?_, ?_⟩
      · intro n hn
        rcases mem_union.mp hn with hn | hn
        · exact ⟨u + 1, by omega, le_rfl, (ha n hn).1⟩
        · obtain ⟨v, hl, hh, hv⟩ := hs n hn
          exact ⟨v, hl, by omega, hv⟩
      · rw [sum_union hdis, ← sub_sub]
        exact hs'
  exact run (100 * t) (by omega) le_rfl R (budget_start ht hlo hhi) hR

end MathlibExt.NumberTheory.EgyptianLeastStart
