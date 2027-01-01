/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting multiples with a marked factor

Removing a marked factor $p$ from $n$ leaves a periodic condition on $n/p$. Counting that
condition before summing over $p$ lets one bound the number of eligible cofactors pointwise.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset

private theorem count_scaled {p Q L : ℕ} (hp : 0 < p) (hQ : 0 < Q) (hL : 0 < L)
    (hd : p * L ∣ Q) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (n % L) ↔ P n) :
    (↑((range Q).filter (fun n ↦ p ∣ n ∧ P (n / p))).card : ℝ) / Q =
      (((range L).filter P).card : ℝ) / L / p := by
  obtain ⟨k, rfl⟩ := hd
  rw [show p * L * k = p * (k * L) by ring, card_filter_multiples p (k * L) hp _ (fun _ h ↦ h.1)]
  simp only [dvd_mul_right, Nat.mul_div_cancel_left _ hp, true_and,
    card_filter_periodic L k hL P hP, Nat.cast_mul]
  have hk : k ≠ 0 := by rintro rfl; simp at hQ
  field_simp [Nat.cast_ne_zero.mpr hk, Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hL.ne']

private theorem marked_row {m : ℕ} {s u : Finset ℕ} {M : ℝ}
    (hM : ∀ a ∈ u, (∑ p ∈ s with a * p ≡ 1 [MOD m], (p : ℝ)⁻¹) ≤ M) :
    (∑ p ∈ s with ∃ a ∈ u, a * p ≡ 1 [MOD m], (p : ℝ)⁻¹) ≤ u.card * M := by
  classical
  rw [sum_filter]
  calc
    _ ≤ ∑ p ∈ s, ∑ a ∈ u, if a * p ≡ 1 [MOD m] then (p : ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro p _
      split_ifs with h
      · obtain ⟨a, ha, hap⟩ := h
        simpa only [hap, ite_true] using (single_le_sum (s := u)
          (f := fun a ↦ if a * p ≡ 1 [MOD m] then (p : ℝ)⁻¹ else 0)
          (fun _ _ ↦ by split <;> positivity) ha)
      · exact sum_nonneg fun _ _ ↦ by split <;> positivity
    _ = ∑ a ∈ u, ∑ p ∈ s with a * p ≡ 1 [MOD m], (p : ℝ)⁻¹ := by
      simp_rw [sum_comm (s := s), sum_filter]
    _ ≤ ∑ _ ∈ u, M := sum_le_sum hM
    _ = _ := by simp

/-- **Counting divisors with a marked factor.** Suppose $L,Q>0$ and $pL\mid Q$ for each $p$
in a finite set $S$ of positive integers. Let $U(r)$ be a set of cofactors depending
only on $r$ modulo $L$ and of mean cardinality at most $B$ over one period. Suppose that,
for each such cofactor $u$, the reciprocals of the
$p\in S$ with $up\equiv 1\pmod m$ sum to at most $M\ge 0$. The fraction of $n<Q$ admitting
$p\in S$ dividing $n$ and $u\in U(n/p)$ with $up\equiv 1\pmod m$ is at most $BM$. -/
public theorem marked_fraction_le {m Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ p * L ∣ Q) (U : ℕ → Finset ℕ) (hper : ∀ n, U (n % L) = U n)
    {B M : ℝ} (hB : (∑ n ∈ range L, ((U n).card : ℝ)) / L ≤ B) (hM0 : 0 ≤ M)
    (hM : ∀ n u, u ∈ U n → (∑ p ∈ s with u * p ≡ 1 [MOD m], (p : ℝ)⁻¹) ≤ M) :
    ((range Q).filter (fun n ↦
      ∃ p ∈ s, p ∣ n ∧ ∃ u ∈ U (n / p), u * p ≡ 1 [MOD m])).card / (Q : ℝ) ≤ B * M := by
  classical
  let P (p r : ℕ) := ∃ u ∈ U r, u * p ≡ 1 [MOD m]
  let F (p : ℕ) := (range Q).filter (fun n ↦ p ∣ n ∧ P p (n / p))
  have hcard : ((range Q).filter (fun n ↦ ∃ p ∈ s, p ∣ n ∧ P p (n / p))).card ≤ ∑ p ∈ s,
    (F p).card := by
    apply le_trans (card_le_card (t := s.biUnion F) _) card_biUnion_le
    intro n hn
    obtain ⟨hN, p, hp, hd, h⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hN, hd, h⟩⟩
  have hp (p : ℕ) (hp : p ∈ s) : (↑(F p).card : ℝ) / Q =
      (∑ r ∈ range L, if P p r then (p : ℝ)⁻¹ else 0) / L := by
    rw [count_scaled (hs p hp).1 hQ hL (hs p hp).2 (P p) (fun n ↦ by simp only [P, hper])]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)).trans
  rw [Nat.cast_sum, sum_div, sum_congr rfl hp, ← sum_div, sum_comm,
    div_le_iff₀ (Nat.cast_pos.mpr hL)]
  calc
    _ ≤ ∑ r ∈ range L, ((U r).card : ℝ) * M := by
      apply sum_le_sum
      intro r _
      rw [← sum_filter]
      exact marked_row (hM r)
    _ ≤ _ := by
      rw [← sum_mul, mul_right_comm B M]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr hL)).mp hB) hM0

end MathlibExt.NumberTheory.OneModDivisorDensity
