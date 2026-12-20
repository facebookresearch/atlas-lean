/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.CommaSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.CommaDangerIntervalCount

/-!
# Uncovered non-escaping comma values

For bases `b ≥ 3` and exponents `k ≥ 3`, the uncovered non-escaping values are counted by
positive triangular-number differences. The proof subtracts the previous-base shift image
from the interval count and reindexes the difference of the coefficient sets.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 16 (`jis-2025-25.5.5-lem-16`).
-/

namespace MetaMathlibExt

open Finset

private theorem triangular_twice (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h := sum_range_id_mul_two (n + 1)
  rw [sum_range_id] at h
  simpa only [Nat.add_sub_cancel, Nat.mul_comm] using h

private theorem triangular_add (n a : ℕ) :
    (n + a) * (n + a + 1) / 2 = a * (a + 1) / 2 + n * (n + 1) / 2 + a * n := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  conv_rhs => rw [Nat.mul_add, Nat.mul_add, triangular_twice, triangular_twice]
  rw [triangular_twice]
  ring

private theorem triangular_step (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + n + 1 := by
  have h := Nat.triangle_succ (n + 1)
  simp only [Nat.add_sub_cancel, Nat.mul_comm] at h
  simpa only [Nat.add_assoc] using h

private theorem coefficient_weight (n j : ℕ) :
    n * (n + 3) / 2 + j * n = n * (n + 1) / 2 + (j + 1) * n := by
  have h : n * (n + 3) = n * (n + 1) + 2 * n := by ring
  rw [h, ← triangular_twice n, Nat.add_mul, Nat.one_mul]
  omega

private def coefficients (b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 b ×ˢ range (b + 1)).filter fun p =>
    p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ b

private theorem mem_coefficients {b : ℕ} {p : ℕ × ℕ} : p ∈ coefficients b ↔
    0 < p.1 ∧ p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ b := by
  simp only [coefficients, mem_filter, mem_product, mem_Icc, mem_range,
    Nat.lt_succ_iff, and_assoc]
  constructor
  · exact fun ⟨h, _, _, hp⟩ => ⟨h, hp⟩
  · rintro ⟨hn, he⟩
    have h₁ := Nat.le_mul_of_pos_left p.1 (by omega : 0 < p.2 + 1)
    have h₂ := Nat.le_mul_of_pos_right (p.2 + 1) hn
    rw [coefficient_weight] at he
    exact ⟨hn, by omega, by omega, by rwa [coefficient_weight]⟩

private theorem coefficients_subset (b : ℕ) : coefficients (b - 1) ⊆ coefficients b := by
  intro p hp
  obtain ⟨hn, hw⟩ := mem_coefficients.1 hp
  exact mem_coefficients.2 ⟨hn, hw.trans (Nat.sub_le _ _)⟩

private theorem coefficient_difference_card (b : ℕ) (hb : 0 < b) :
    (coefficients b \ coefficients (b - 1)).card =
      ((range (b + 1) ×ˢ range (b + 1)).filter fun p =>
        1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = b).card := by
  have hmem (p : ℕ × ℕ) : p ∈ coefficients b \ coefficients (b - 1) ↔
      0 < p.1 ∧ p.1 * (p.1 + 3) / 2 + p.2 * p.1 = b := by
    simp only [mem_sdiff, mem_coefficients]
    omega
  have hmono : StrictMono (fun n : ℕ => n * (n + 1) / 2) :=
    strictMono_nat_of_lt_succ fun n => by rw [triangular_step]; omega
  have hright (p : ℕ × ℕ) :
      p ∈ ((range (b + 1) ×ˢ range (b + 1)).filter fun p =>
        1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = b) ↔
      p.1 ≤ b ∧ p.2 ≤ b ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧
        p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = b := by
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc]
  refine card_nbij' (fun p => (p.1 + (p.2 + 1), p.2 + 1))
    (fun p => (p.1 - p.2, p.2 - 1)) ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ hp
    obtain ⟨hn, hw⟩ := (hmem _).1 hp
    change 0 < n at hn
    change n * (n + 3) / 2 + j * n = b at hw
    have he : (n + (j + 1)) * (n + (j + 1) + 1) / 2 =
        b + (j + 1) * (j + 1 + 1) / 2 := by
      rw [triangular_add]
      rw [coefficient_weight] at hw
      omega
    have hi : n + (j + 1) ≤ b := by
      have ht := triangular_step (n + (j + 1) - 1)
      conv_lhs at ht => rw [Nat.sub_add_cancel (by omega : 1 ≤ n + (j + 1))]
      have hle := hmono.monotone (by omega : j + 1 ≤ n + (j + 1) - 1)
      omega
    apply (hright (n + (j + 1), j + 1)).2
    dsimp only
    exact ⟨hi, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, a⟩ hp
    obtain ⟨_, _, ha, hai, he⟩ := (hright _).1 hp
    change 1 ≤ a at ha
    change a < i at hai
    change i * (i + 1) / 2 - a * (a + 1) / 2 = b at he
    change (i - a, a - 1) ∈ coefficients b \ coefficients (b - 1)
    apply (hmem (i - a, a - 1)).2
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [coefficient_weight, Nat.sub_add_cancel ha]
    have ht := triangular_add (i - a) a
    conv_lhs at ht => rw [Nat.sub_add_cancel hai.le]
    have hle := hmono.monotone hai.le
    omega
  · rintro ⟨n, j⟩ _
    simp
  · rintro ⟨i, a⟩ hp
    obtain ⟨_, _, ha, hai, _⟩ := (hright _).1 hp
    change 1 ≤ a at ha
    change a < i at hai
    dsimp only
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hai.le]

@[expose] public section

open Classical in
/-- For `b ≥ 3`, the elements of `I_k(b)` (`k ≥ 3`) not covered by the injection of Lemma 15 are in
bijection with the representations `b = T(i) - T(j)`, `i > j ≥ 1`, as a difference of two positive
triangular numbers `T(n) = n(n + 1)/2`; stated as equality of cardinalities.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 16 (`jis-2025-25.5.5-lem-16`). -/
public theorem commaNotReach_uncovered_card (b k : ℕ) (hb : 3 ≤ b) (hk : 3 ≤ k) :
    let notReach : ℕ → ℕ → Prop := fun c v =>
      c ^ k - c ^ 2 ≤ v ∧ v < c ^ k ∧ ∀ t, Relation.ReflTransGen (IsCommaSucc c) v t → t < c ^ k
    ((Finset.Ico (b ^ k - b ^ 2) (b ^ k)).filter fun w => notReach b w ∧
        ¬ ∃ r < b - 1, ∃ s < b - 1, notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ∧
          w = b ^ k - b ^ 2 + (r + 1) * b + s).card =
      ((Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter fun p =>
        1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 * (p.1 + 1) / 2 - p.2 * (p.2 + 1) / 2 = b).card
    := by
  let notReach : ℕ → ℕ → Prop := fun c v =>
    c ^ k - c ^ 2 ≤ v ∧ v < c ^ k ∧
      ∀ t, Relation.ReflTransGen (IsCommaSucc c) v t → t < c ^ k
  let starts (c : ℕ) := (Ico (c ^ k - c ^ 2) (c ^ k)).filter (notReach c)
  let digits := (range (b - 1) ×ˢ range (b - 1)).filter fun p =>
    notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + p.1 * (b - 1) + p.2)
  let shifted := digits.image fun p => b ^ k - b ^ 2 + (p.1 + 1) * b + p.2
  have hstarts (c v : ℕ) : v ∈ starts c ↔ notReach c v := by
    simp only [starts, mem_filter, mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
  have hdigits (p : ℕ × ℕ) : p ∈ digits ↔ p.1 < b - 1 ∧ p.2 < b - 1 ∧
      notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + p.1 * (b - 1) + p.2) := by
    simp only [digits, mem_filter, mem_product, mem_range, and_assoc]
  have hshifted (w : ℕ) : w ∈ shifted ↔ ∃ r < b - 1, ∃ s < b - 1,
      notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ∧
        w = b ^ k - b ^ 2 + (r + 1) * b + s := by
    simp only [shifted, mem_image, hdigits]
    constructor
    · rintro ⟨⟨r, s⟩, ⟨hr, hs, hn⟩, he⟩
      exact ⟨r, hr, s, hs, hn, he.symm⟩
    · rintro ⟨r, hr, s, hs, hn, he⟩
      exact ⟨(r, s), ⟨hr, hs, hn⟩, he.symm⟩
  have hsub : shifted ⊆ starts b := by
    intro w hw
    obtain ⟨r, hr, s, hs, hn, rfl⟩ := (hshifted w).1 hw
    exact (hstarts _ _).2 ((commaNotReach_shift_injection b k hb hk).1 r s hr hs hn)
  have hcard : shifted.card = (starts (b - 1)).card := by
    have himage : shifted.card = digits.card := by
      apply card_image_of_injOn
      intro p hp q hq he
      obtain ⟨hr, hs, _⟩ := (hdigits p).1 hp
      obtain ⟨hr', hs', _⟩ := (hdigits q).1 hq
      exact Prod.ext_iff.2 ((commaNotReach_shift_injection b k hb hk).2.1
        _ _ _ _ hr hs hr' hs' he)
    rw [himage]
    refine card_nbij (fun p => (b - 1) ^ k - (b - 1) ^ 2 + p.1 * (b - 1) + p.2)
      (fun p hp => (hstarts _ _).2 ((hdigits p).1 hp).2.2) ?_ ?_
    · intro p hp q hq he
      have hs := ((hdigits p).1 hp).2.1
      have hs' := ((hdigits q).1 hq).2.1
      dsimp only at he
      have hh : p.1 * (b - 1) + p.2 = q.1 * (b - 1) + q.2 := by omega
      have hy : p.2 = q.2 := by
        simpa only [Nat.mul_add_mod_of_lt hs, Nat.mul_add_mod_of_lt hs']
          using congrArg (· % (b - 1)) hh
      exact Prod.ext (Nat.mul_right_cancel (by omega : 0 < b - 1) (by omega)) hy
    · intro v hv
      obtain ⟨hlo, hhi, _⟩ := (hstarts _ _).1 hv
      let u := v - ((b - 1) ^ k - (b - 1) ^ 2)
      have hs : u % (b - 1) < b - 1 := Nat.mod_lt _ (by omega)
      have hp : (b - 1) ^ 2 ≤ (b - 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hu : u < (b - 1) * (b - 1) := by
        dsimp only [u]
        simp only [Nat.pow_two] at hp hlo ⊢
        omega
      have hr : u / (b - 1) < b - 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hu
      have he : (b - 1) ^ k - (b - 1) ^ 2 + u / (b - 1) * (b - 1) + u % (b - 1) = v := by
        rw [Nat.add_assoc, Nat.div_add_mod']
        exact Nat.add_sub_of_le hlo
      exact ⟨(u / (b - 1), u % (b - 1)), (hdigits _).2
        ⟨hr, hs, he ▸ (hstarts _ _).1 hv⟩, he⟩
  have hcount (c : ℕ) (hc : 2 ≤ c) : (starts c).card + 1 = (coefficients c).card := by
    have he : starts c = ((Ico (c ^ k - c ^ 2) (c ^ k)).filter fun v =>
        ∀ t, Relation.ReflTransGen (IsCommaSucc c) v t → t < c ^ k) := by
      ext v
      simp only [starts, mem_filter, mem_Ico, notReach]
      tauto
    rw [he]
    exact commaDangerInterval_card_not_reach c k hc hk
  have huncovered :
      ((Ico (b ^ k - b ^ 2) (b ^ k)).filter fun w => notReach b w ∧
        ¬ ∃ r < b - 1, ∃ s < b - 1,
          notReach (b - 1) ((b - 1) ^ k - (b - 1) ^ 2 + r * (b - 1) + s) ∧
          w = b ^ k - b ^ 2 + (r + 1) * b + s) = starts b \ shifted := by
    ext w
    simp only [mem_filter, mem_Ico, mem_sdiff, hstarts, hshifted]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩
  dsimp only
  rw [huncovered, ← coefficient_difference_card b (by omega)]
  have h₁ := card_sdiff_add_card_eq_card hsub
  have h₂ := card_sdiff_add_card_eq_card (coefficients_subset b)
  have h₃ := hcount b (by omega)
  have h₄ := hcount (b - 1) (by omega)
  omega

end

end MetaMathlibExt
