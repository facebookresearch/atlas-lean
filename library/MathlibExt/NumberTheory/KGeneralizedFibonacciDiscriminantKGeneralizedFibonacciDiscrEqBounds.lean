/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.KGeneralizedFibonacciDiscriminant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev

/-!
# Absolute bounds in Luca's discriminant equation

`MetaMathlibExt.kGeneralizedFibonacci_discr_eq_bounds` proves that a solution of Luca's
discriminant equation with recurrence order `k > 100` satisfies `k < 2 * 10 ^ 16` and
`2 * n < 3 * 10 ^ 18`. Congruences for the recurrence constrain the index modulo `k + 1`.
For large `k`, this would place an integer multiple of `Real.log 2` too close to an integer.
Rational approximations and an explicit integral bound exclude that possibility.

## Reference

Florian Luca, *On the Discriminant of the k-Generalized Fibonacci Polynomial, II*,
The Fibonacci Quarterly 62 (2024), no. 3, Lemma 2.
-/

namespace MetaMathlibExt

section Recurrence

variable {k : ℕ} {F : ℤ → ℤ}
variable (hFzero : ∀ t : ℤ, 2 - (k : ℤ) ≤ t → t < 1 → F t = 0) (hFone : F 1 = 1)
variable (hFrec : ∀ t : ℤ, 1 < t → F t = ∑ i ∈ Finset.range k, F (t - 1 - (i : ℤ)))

include hFzero hFone hFrec in
private lemma value_two (hk : 0 < k) : F 2 = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hFrec 2 (by norm_num), Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range j, F (2 - 1 - ((i + 1 : ℕ) : ℤ)) = 0 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply hFzero <;> omega
  rw [Finset.sum_eq_zero hz]
  simpa using hFone

-- The two windows share every term except the incoming and outgoing terms.
include hFrec in
private lemma value_next (hk : 0 < k) {t : ℤ} (ht : 1 < t) :
    F (t + 1) = 2 * F t - F (t - k) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h₁ := hFrec (t + 1) (by omega)
  have h₂ := hFrec t ht
  rw [hj, Finset.sum_range_succ'] at h₁
  rw [hj, Finset.sum_range_succ] at h₂
  have he (i : ℕ) : t - ((i + 1 : ℕ) : ℤ) = t - 1 - (i : ℤ) := by omega
  simp only [Nat.cast_zero, sub_zero, add_sub_cancel_right, he] at h₁
  have htj : t - 1 - (j : ℤ) = t - (k : ℤ) := by omega
  rw [htj] at h₂
  linarith only [h₁, h₂]

include hFzero hFone hFrec in
private lemma value_nonneg (hk : 2 ≤ k) {t : ℤ} (ht : 2 - (k : ℤ) ≤ t) : 0 ≤ F t := by
  by_cases h : 1 ≤ t
  · have hn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    rw [← hn]
    generalize t.toNat = n
    clear hn h ht t
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_trichotomy n 1 with h0 | h1 | hn
      · exact le_of_eq (hFzero n (by omega) (by omega)).symm
      · simp [h1, hFone]
      · rw [hFrec n (by omega)]
        apply Finset.sum_nonneg
        intro i hi
        have hik := Finset.mem_range.mp hi
        by_cases hsmall : (n : ℤ) - 1 - i < 1
        · exact le_of_eq (hFzero _ (by omega) hsmall).symm
        · have hcast : (↑((n : ℤ) - 1 - i).toNat : ℤ) = (n : ℤ) - 1 - i := by omega
          rw [← hcast]
          exact ih _ (by omega)
  · exact le_of_eq (hFzero t ht (by omega)).symm

include hFzero hFone hFrec in
private lemma value_geometric_error (hk : 2 ≤ k) (m : ℕ) :
    0 ≤ (2 : ℤ) ^ m - F ((m : ℤ) + 2) ∧
      (2 : ℤ) ^ k * (2 ^ m - F ((m : ℤ) + 2)) ≤ m * (2 : ℤ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [value_two hFzero hFone hFrec (by omega : 0 < k)]
    | succ j =>
      have hj := ih j (by omega)
      have ht := value_next hFrec (by omega : 0 < k) (t := (j : ℤ) + 2) (by omega)
      have hn := value_nonneg hFzero hFone hFrec hk (t := (j : ℤ) + 2 - k) (by omega)
      have he : (2 : ℤ) ^ (j + 1) - F ((j + 1 : ℕ) + 2 : ℤ) =
          2 * (2 ^ j - F ((j : ℤ) + 2)) + F ((j : ℤ) + 2 - k) := by
        have hcast : ((j + 1 : ℕ) : ℤ) + 2 = (j : ℤ) + 2 + 1 := by omega
        rw [hcast, ht, pow_succ]
        ring
      have htail : (2 : ℤ) ^ k * F ((j : ℤ) + 2 - k) ≤ 2 ^ (j + 1) := by
        rcases lt_trichotomy ((j : ℤ) + 2 - k) 1 with hlo | heq | hhi
        · rw [hFzero _ (by omega) hlo, mul_zero]
          positivity
        · rw [heq, hFone, mul_one]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        · have hcast : ((j - k : ℕ) : ℤ) + 2 = (j : ℤ) + 2 - k := by omega
          have hbound := (ih (j - k) (by omega)).1
          rw [hcast] at hbound
          calc
            (2 : ℤ) ^ k * F ((j : ℤ) + 2 - k) ≤ 2 ^ k * 2 ^ (j - k) :=
              mul_le_mul_of_nonneg_left (sub_nonneg.mp hbound) (by positivity)
            _ ≤ 2 ^ (j + 1) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [he]
      constructor
      · linarith only [hj.1, hn]
      · have hmul := mul_le_mul_of_nonneg_left hj.2 (by norm_num : (0 : ℤ) ≤ 2)
        push_cast
        rw [pow_succ] at htail ⊢
        linarith only [hmul, htail]

include hFzero hFone hFrec in
private lemma first_block (hk : 2 ≤ k) (r : ℕ) (hr : r ≤ k) :
    F ((r : ℤ) + 1) = 2 ^ (r - 1) := by
  induction r with
  | zero => simpa using hFone
  | succ r ih =>
    cases r with
    | zero =>
      simpa using value_two hFzero hFone hFrec (by omega : 0 < k)
    | succ j =>
      have h := value_next hFrec (by omega : 0 < k) (t := (j : ℤ) + 2) (by omega)
      have hinit := ih (by omega)
      have he : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by omega
      rw [he] at hinit
      have hz := hFzero ((j : ℤ) + 2 - k) (by omega) (by omega)
      rw [hinit, hz, sub_zero] at h
      have he' : ((j + 1 + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 + 1 := by omega
      rw [he', h]
      simp [pow_succ']

-- Coefficients of `(1-X)/(1-2*X)^(q+1)` after removing the factor `2^(r-1)`.
private def blockWeight (q r : ℕ) : ℤ :=
  2 * ((q + r + 1).choose q : ℤ) - ((q + r).choose q : ℤ)

private lemma blockWeight_zero_right (q : ℕ) : blockWeight q 0 = 2 * (q : ℤ) + 1 := by
  simp [blockWeight, Nat.choose_succ_self_right]
  ring

private lemma blockWeight_succ (q r : ℕ) :
    blockWeight (q + 1) (r + 1) = blockWeight (q + 1) r + blockWeight q (r + 1) := by
  have h₁ := Nat.choose_succ_succ' (q + (r + 1) + 1) q
  have h₂ := Nat.choose_succ_succ' (q + (r + 1)) q
  have he₁ : q + 1 + (r + 1) + 1 = q + (r + 1) + 1 + 1 := by omega
  have he₂ : q + 1 + (r + 1) = q + (r + 1) + 1 := by omega
  have he₃ : q + 1 + r = q + (r + 1) := by omega
  unfold blockWeight
  rw [he₁, he₂, he₃, h₁, h₂]
  push_cast
  ring

private def blockResidue (q : ℕ) : ℕ → ℤ
  | 0 => (-1) ^ q
  | r + 1 => (-1) ^ q * 2 ^ r * blockWeight q r

private lemma residue_succ (q r : ℕ) :
    blockResidue (q + 1) (r + 1) =
      2 * blockResidue (q + 1) r - blockResidue q (r + 1) := by
  cases r with
  | zero =>
    simp only [blockResidue, blockWeight_zero_right, pow_succ (-1 : ℤ) q, pow_zero, mul_one,
      Nat.cast_add, Nat.cast_one]
    ring
  | succ r =>
    simp only [blockResidue, blockWeight_succ, pow_succ (-1 : ℤ) q, pow_succ (2 : ℤ) r]
    ring

private lemma residue_last_dvd (q : ℕ) {k : ℕ} (hk : 0 < k) :
    (2 : ℤ) ^ k ∣ 2 * blockResidue q k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨(-1 : ℤ) ^ q * blockWeight q j, ?_⟩
  rw [blockResidue, pow_succ]
  ring

include hFzero hFone hFrec in
private lemma value_mod_block (hk : 2 ≤ k) (q r : ℕ) (hr : r ≤ k) :
    F ((q * (k + 1) + r + 1 : ℕ) : ℤ) ≡ blockResidue q r [ZMOD (2 : ℤ) ^ (k + (r - 1))] := by
  induction q generalizing r with
  | zero =>
    have h := first_block hFzero hFone hFrec hk r hr
    have hf : F ((r : ℤ) + 1) = blockResidue 0 r := by
      rw [h]
      cases r <;> simp [blockResidue, blockWeight]
    simp [hf]
  | succ q ih =>
    induction r with
    | zero =>
      have he : F (((q + 1) * (k + 1) + 0 + 1 : ℕ) : ℤ) =
          2 * F ((q * (k + 1) + k + 1 : ℕ) : ℤ) - F ((q * (k + 1) + 0 + 1 : ℕ) : ℤ) := by
        have ht := value_next hFrec (by omega : 0 < k)
          (t := ((q * (k + 1) + k + 1 : ℕ) : ℤ)) (by omega)
        have ha : (((q + 1) * (k + 1) + 0 + 1 : ℕ) : ℤ) =
            ((q * (k + 1) + k + 1 : ℕ) : ℤ) + 1 := by rw [Nat.succ_mul]; omega
        have hb : (((q * (k + 1) + k + 1 : ℕ) : ℤ)) - k =
            ((q * (k + 1) + 0 + 1 : ℕ) : ℤ) := by omega
        rw [ha, ← hb]
        exact ht
      have hprev := (ih k le_rfl).of_dvd (pow_dvd_pow (2 : ℤ) (by omega : k ≤ k + (k - 1)))
      have hprev' : 2 * F ((q * (k + 1) + k + 1 : ℕ) : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ k] :=
        (hprev.mul_left 2).trans (residue_last_dvd q (by omega)).modEq_zero_int
      have h := hprev'.sub (ih 0 (by omega))
      rw [he]
      simpa [blockResidue, pow_succ (-1 : ℤ) q] using h
    | succ r ihr =>
      have he : F (((q + 1) * (k + 1) + (r + 1) + 1 : ℕ) : ℤ) =
          2 * F (((q + 1) * (k + 1) + r + 1 : ℕ) : ℤ) -
            F ((q * (k + 1) + (r + 1) + 1 : ℕ) : ℤ) := by
        have ht := value_next hFrec (by omega : 0 < k)
          (t := (((q + 1) * (k + 1) + r + 1 : ℕ) : ℤ)) (by rw [Nat.succ_mul]; omega)
        have hsub : (((q + 1) * (k + 1) + r + 1 : ℕ) : ℤ) - k =
            ((q * (k + 1) + (r + 1) + 1 : ℕ) : ℤ) := by rw [Nat.succ_mul]; omega
        rw [hsub] at ht
        convert ht using 2 ; omega
      rw [he, residue_succ]
      apply Int.ModEq.sub _ (ih (r + 1) hr)
      cases r with
      | zero => simpa using (ihr (by omega)).mul_left 2
      | succ r =>
        have h := (ihr (by omega)).mul_left' (c := 2)
        simpa [← Nat.add_assoc, pow_succ'] using h

end Recurrence

private lemma polynomial_dyadic {d start : ℕ} {C : ℝ} (hd : d ≤ 4) (hs : 54 ≤ start)
    (hC : 0 ≤ C) (hinit : C * ((start : ℝ) + 5) ^ d ≤ 2 ^ start) :
    ∀ t : ℕ, start ≤ t → C * ((t : ℝ) + 5) ^ d ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hinit
  | succ t ht ih =>
    have htR : (54 : ℝ) ≤ t := by exact_mod_cast hs.trans ht
    rw [Nat.cast_succ, pow_succ (2 : ℝ)]
    have hstep : (t : ℝ) + 1 + 5 ≤ (9 / 8) * ((t : ℝ) + 5) := by linarith
    have hratio : (9 / 8 : ℝ) ^ d ≤ 2 :=
      (pow_le_pow_right₀ (by norm_num) hd).trans (by norm_num)
    calc
      C * ((t : ℝ) + 1 + 5) ^ d ≤ C * ((9 / 8) * ((t : ℝ) + 5)) ^ d := by
        gcongr
      _ = ((9 / 8 : ℝ) ^ d) * (C * ((t : ℝ) + 5) ^ d) := by rw [mul_pow]; ring
      _ ≤ 2 * 2 ^ t := by gcongr
      _ = _ := mul_comm _ _

private lemma log_interval {x e : ℝ} (hx : 0 ≤ x) (he : x ≤ e) (he' : e ≤ 1 / 2) :
    -2 * e ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ 0 := by
  have hp : 0 < 1 - x := by linarith
  refine ⟨?_, Real.log_nonpos hp.le (by linarith)⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [inv_eq_one_div, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  nlinarith only [hx, he, he', mul_nonneg (sub_nonneg.mpr (hx.trans he))
    (show 0 ≤ 1 - 2 * x by linarith)]

-- Both sides of the equation are within a small relative error of their leading terms.
private lemma log_solution (k : ℕ) (hk : 100 < k)
    (F : ℤ → ℤ) (hFzero : ∀ t : ℤ, 2 - (k : ℤ) ≤ t → t < 1 → F t = 0) (hFone : F 1 = 1)
    (hFrec : ∀ t : ℤ, 1 < t → F t = ∑ i ∈ Finset.range k, F (t - 1 - (i : ℤ)))
    (n : ℕ)
    (h7 : F n * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    |((n : ℝ) - (k : ℝ) - 3) * Real.log 2 - (k : ℝ) * Real.log k +
      2 * Real.log ((k : ℝ) - 1)| ≤ 1 / (k : ℝ) := by
  have hkR : (100 : ℝ) < k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by positivity
  have hk₁ : 1 < (k : ℝ) - 1 := by linarith
  have hl := kGeneralizedFibonacci_discr_eq_index_bounds k hk F hFzero hFone hFrec n h7
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hnum : 0 ≤ (k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1) := by
    have hmon := Real.log_le_log (by linarith : 0 < (k : ℝ) - 1)
      (by linarith : (k : ℝ) - 1 ≤ k)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ k)
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ k))
    linarith only [hmon, hmul]
  have hn : 2 ≤ n := by
    have hn' : (2 : ℝ) < n := by
      linarith only [hl.1, hkR, div_nonneg hnum hlog2pos.le]
    exact_mod_cast hn'.le
  have hnupper : (n : ℝ) < 3 * (k : ℝ) ^ 2 := by
    have hb : ((k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1)) / Real.log 2 ≤
        2 * (k : ℝ) * (k : ℝ) := by
      apply (div_le_iff₀ hlog2pos).2
      have hlog := Real.log_le_sub_one_of_pos hkpos
      have hmul := mul_le_mul_of_nonneg_left hlog hkpos.le
      have hmul' := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 2 * (k : ℝ) * k)
      nlinarith only [hmul, hmul', hkpos, Real.log_nonneg hk₁.le]
    nlinarith only [hb, hl.2, hkR, mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 100 by linarith) hkpos.le]
  let m := n - 2
  have hm : ((m : ℕ) : ℤ) + 2 = n := by dsimp [m]; omega
  have hmR : (m : ℝ) = (n : ℝ) - 2 := by
    dsimp [m]
    push_cast [Nat.cast_sub hn]
    rfl
  let P : ℝ := 2 ^ m
  let D : ℝ := 2 ^ k
  let A : ℝ := 2 ^ (k + 1) * (k : ℝ) ^ k
  let e : ℝ := (P - (F n : ℝ)) / P
  let c : ℝ := ((k : ℝ) + 1) ^ (k + 1) / A
  let ε : ℝ := 1 / (2 * (k : ℝ))
  have hP : 0 < P := by positivity
  have hD : 0 < D := by positivity
  have hA : 0 < A := by positivity
  have hε : ε ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdy : (80 : ℝ) * (k : ℝ) ^ 3 ≤ D := by
    calc
      80 * (k : ℝ) ^ 3 ≤ 80 * ((k : ℝ) + 5) ^ 3 := by gcongr; linarith
      _ ≤ D := polynomial_dyadic (start := 101) (by decide) (by decide) (by norm_num)
        (by norm_num) k hk
  have hsc : (3 : ℝ) * (k : ℝ) ^ 2 / D ≤ ε := by
    apply (div_le_iff₀ hD).2
    dsimp [ε]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hdy, pow_nonneg hkpos.le 3]
  obtain ⟨hnonneg, herr⟩ := value_geometric_error hFzero hFone hFrec (by omega) m
  rw [hm] at hnonneg herr
  have hnonnegR : 0 ≤ P - (F n : ℝ) := by dsimp [P]; exact_mod_cast hnonneg
  have he0 : 0 ≤ e := div_nonneg hnonnegR hP.le
  have heε : e ≤ ε := by
    refine le_trans ?_ hsc
    have herrR : D * (P - (F n : ℝ)) ≤ (m : ℝ) * P := by
      dsimp [D, P]
      exact_mod_cast herr
    dsimp [e]
    rw [div_le_div_iff₀ hP hD]
    have hmul := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 3 * (k : ℝ) ^ 2 by
      rw [hmR]; linarith only [hnupper]) hP.le
    linarith only [herrR, hmul]
  have hc0 : 0 ≤ c := by positivity
  have hcε : c ≤ ε := by
    refine le_trans ?_ hsc
    have heq : D * c = (k + 1 : ℝ) / 2 * (1 + (k : ℝ)⁻¹) ^ k := by
      dsimp [D, c, A]
      have hx : 1 + (k : ℝ)⁻¹ = ((k : ℝ) + 1) / k := by field_simp
      rw [hx, div_pow, pow_succ (2 : ℝ), pow_succ ((k : ℝ) + 1)]
      field_simp
    have hpow : (1 + (k : ℝ)⁻¹) ^ k ≤ 3 :=
      Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ((k : ℝ) + 1) / 2)
    apply (le_div_iff₀ hD).2
    nlinarith only [heq, hmul, hkR, mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) hkpos.le]
  have hf : (F n : ℝ) = P * (1 - e) := by dsimp [e]; field_simp; ring
  have h7R : (F n : ℝ) * ((k : ℝ) - 1) ^ 2 = A - ((k : ℝ) + 1) ^ (k + 1) := by
    dsimp [A]
    exact_mod_cast h7
  have ha : A - ((k : ℝ) + 1) ^ (k + 1) = A * (1 - c) := by
    dsimp [c]
    field_simp
  rw [hf, ha] at h7R
  have hlog := congrArg Real.log h7R
  have hepos : 0 < 1 - e := by linarith only [heε, hε]
  have hcpos : 0 < 1 - c := by linarith only [hcε, hε]
  rw [Real.log_mul (mul_ne_zero hP.ne' hepos.ne') (by positivity),
    Real.log_mul hP.ne' hepos.ne', Real.log_mul hA.ne' hcpos.ne', Real.log_pow] at hlog
  dsimp [P, A] at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_one, hmR] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  obtain ⟨hemin, hemax⟩ := log_interval he0 heε hε
  obtain ⟨hcmin, hcmax⟩ := log_interval hc0 hcε hε
  have htwoε : 2 * ε = 1 / (k : ℝ) := by dsimp [ε]; ring
  rw [abs_le]
  constructor <;> linarith only [hlog, hemin, hemax, hcmin, hcmax, htwoε]

private lemma solution_near_block (k : ℕ) (hk : 100 < k)
    (F : ℤ → ℤ) (hFzero : ∀ t : ℤ, 2 - (k : ℤ) ≤ t → t < 1 → F t = 0) (hFone : F 1 = 1)
    (hFrec : ∀ t : ℤ, 1 < t → F t = ∑ i ∈ Finset.range k, F (t - 1 - (i : ℤ)))
    (n : ℕ)
    (h7 : F n * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ Nat.log 2 k + 1 ∧ ∃ s : ℤ,
      (n : ℤ) = ((a : ℤ) + 1) * ((k : ℤ) + 1) + s ∧
      |s| ≤ ((Nat.log 2 k : ℤ) + 4) * ((Nat.log 2 k : ℤ) + 1) ∧
      (k = 2 ^ a → 1 ≤ s) := by
  let L := Nat.log 2 k
  have hk₁ : 1 < (k : ℝ) - 1 := by exact_mod_cast (show (1 : ℤ) < (k : ℤ) - 1 by omega)
  have hkR : (100 : ℝ) < k := by exact_mod_cast hk
  have hL : 6 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by norm_num; omega)
  have hLpow : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogUp : Real.log k < ((L : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity : 0 < (k : ℝ))
      (show (k : ℝ) < (2 : ℝ) ^ (L + 1) by exact_mod_cast hLpow)
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hlogDown : 4 * Real.log 2 ≤ Real.log k := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (4 : ℕ))
      (show (2 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) by norm_num; linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hb := kGeneralizedFibonacci_discr_eq_index_bounds k hk F hFzero hFone hFrec n h7
  have hdivUp := (div_lt_iff₀ hlog2).2 (show
      (k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1) <
        (k * (L + 1) : ℝ) * Real.log 2 by
    have h := mul_lt_mul_of_pos_left hlogUp (by positivity : 0 < (k : ℝ))
    linarith only [h, Real.log_nonneg hk₁.le])
  have hdivDown := (le_div_iff₀ hlog2).2 (show
      (4 * ((k : ℝ) - 2)) * Real.log 2 ≤ (k : ℝ) * Real.log k -
        2 * Real.log ((k : ℝ) - 1) by
    have hm := mul_le_mul_of_nonneg_left hlogDown (by linarith : 0 ≤ (k : ℝ) - 2)
    have hl := Real.log_le_log (by linarith : 0 < (k : ℝ) - 1) (by linarith : (k : ℝ) - 1 ≤ k)
    linarith only [hm, hl])
  have hnDown : 2 * (k + 1) < n - 1 := by
    have hnR : (2 : ℝ) * ((k : ℝ) + 1) < (n : ℝ) - 1 := by
      linarith only [hdivDown, hb.1, hkR]
    have hn₁ : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    exact_mod_cast hnR
  have hnUp : n < (L + 2) * (k + 1) := by
    have hLR : (6 : ℝ) ≤ L := by exact_mod_cast hL
    have hnR : (n : ℝ) < ((L : ℝ) + 2) * ((k : ℝ) + 1) := by
      linarith only [hdivUp, hb.2, hLR]
    exact_mod_cast hnR
  let q := (n - 1) / (k + 1)
  let r := (n - 1) % (k + 1)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 hnDown.le
  have hqUp : q ≤ L + 1 := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).2
      (show n - 1 < (L + 2) * (k + 1) by omega)
    omega
  have hr : r ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hn : q * (k + 1) + r + 1 = n := by
    have h := Nat.div_add_mod (n - 1) (k + 1)
    rw [mul_comm] at h
    change q * (k + 1) + r = n - 1 at h
    omega
  have hmod := value_mod_block hFzero hFone hFrec (by omega) q r hr
  rw [hn] at hmod
  -- For even k the right side is odd, forcing r ≤ 1. For odd k the high power of two
  -- dividing the right side forces the residue to lie close to the other end of the block.
  by_cases hkEven : (k : ℤ) ≡ 0 [ZMOD 2]
  · have hplus : (k : ℤ) + 1 ≡ 1 [ZMOD 2] := by simpa using hkEven.add_right 1
    have hfirst : (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k ≡ 0 [ZMOD 2] :=
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k + 1 ≠ 0)) _).modEq_zero_int
    have hrSmall : r ≤ 1 := by
      by_contra! hrbig
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hjpos : 0 < j := by omega
      have hres : (2 : ℤ) ∣ blockResidue q r := by
        rw [hj, blockResidue]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hjpos.ne') _) _
      have hf : F n ≡ 0 [ZMOD 2] := by
        exact (hmod.of_dvd (dvd_pow_self _ (by omega))).trans hres.modEq_zero_int
      have hleft := hf.mul_right (((k : ℤ) - 1) ^ 2)
      have hright := hfirst.sub (hplus.pow (k + 1))
      rw [h7] at hleft
      have hbad := hleft.symm.trans hright
      norm_num [Int.ModEq] at hbad
    refine ⟨q - 1, by omega, by omega, (r : ℤ) + 1, ?_, ?_, fun _ => by omega⟩
    · have hcast : ((q - 1 : ℕ) : ℤ) + 1 = q := by omega
      rw [hcast, ← hn]
      push_cast
      ring
    · rw [abs_of_nonneg (by positivity)]
      have hLR : (6 : ℤ) ≤ L := by exact_mod_cast hL
      have hh : 0 ≤ ((L : ℤ) + 4) * ((L : ℤ) + 1) - 2 := by nlinarith
      change (r : ℤ) + 1 ≤ ((L : ℤ) + 4) * ((L : ℤ) + 1)
      omega
  · have hplus : (2 : ℤ) ∣ (k : ℤ) + 1 := by
      simp only [Int.ModEq, Int.zero_emod] at hkEven
      omega
    have hv : (2 : ℤ) ^ k ∣ F n * ((k : ℤ) - 1) ^ 2 := by
      rw [h7]
      apply dvd_sub
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      · exact (pow_dvd_pow _ (by omega : k ≤ k + 1)).trans (pow_dvd_pow_of_dvd hplus _)
    have hprod : (2 : ℤ) ^ k ∣ blockResidue q r * ((k : ℤ) - 1) ^ 2 :=
      ((hmod.of_dvd (pow_dvd_pow _ (by omega))).mul_right _).dvd_iff.mp hv
    have hunit (z : ℤ) (h : (2 : ℤ) ^ k ∣ (-1 : ℤ) ^ q * z) : (2 : ℤ) ^ k ∣ z := by
      have hh := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ q)
      rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hh
    have hrBound : k - r ≤ (L + 4) * (L + 1) := by
      have hsq : ((k : ℤ) - 1) ^ 2 < 2 ^ (2 * (L + 1)) := by
        rw [mul_comm 2 (L + 1), pow_mul]
        have hcast : (k : ℤ) < (2 : ℤ) ^ (L + 1) := by exact_mod_cast hLpow
        exact pow_lt_pow_left₀ (by omega) (by omega) (by decide)
      cases hrj : r with
      | zero =>
        rw [hrj, blockResidue] at hprod
        have hd : (2 : ℤ) ^ k ∣ ((k : ℤ) - 1) ^ 2 := hunit _ hprod
        have hs : (2 : ℤ) ^ k ≤ ((k : ℤ) - 1) ^ 2 :=
          Int.le_of_dvd (pow_pos (by omega) _) hd
        have hexp : k ≤ 2 * (L + 1) := le_of_not_gt fun h =>
          (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) h.le)) (hs.trans_lt hsq)
        have hm := Nat.mul_le_mul_right (L + 1) (show 2 ≤ L + 4 by omega)
        omega
      | succ j =>
        rw [hrj, blockResidue, mul_assoc, mul_assoc] at hprod
        rw [hrj] at hr
        have hd := hunit _ hprod
        have hj : j ≤ k := by omega
        have hf : (2 : ℤ) ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        rw [hf] at hd
        have hd' := (mul_dvd_mul_iff_left (pow_ne_zero j (by decide : (2 : ℤ) ≠ 0))).mp hd
        have hmon := Nat.choose_le_choose q (by omega : q + j ≤ q + j + 1)
        have hc : 0 < ((q + j + 1).choose q : ℤ) := by
          exact_mod_cast Nat.choose_pos (by omega : q ≤ q + j + 1)
        have hw : 0 < blockWeight q j := by
          unfold blockWeight
          have hmon' : ((q + j).choose q : ℤ) ≤ ((q + j + 1).choose q : ℤ) := by
            exact_mod_cast hmon
          omega
        have hwUp : blockWeight q j ≤ 2 * ((2 : ℤ) ^ (L + 2)) ^ q := by
          have hjq : q + j + 1 ≤ 2 ^ (L + 2) := by
            have hLk : L + 1 ≤ k := by
              have h := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
              have hg : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
              exact hg.trans h
            rw [pow_succ]
            omega
          have hb := (Nat.choose_le_pow (q + j + 1) q).trans
            (Nat.pow_le_pow_left hjq q)
          have hb' : ((q + j + 1).choose q : ℤ) ≤ ((2 : ℤ) ^ (L + 2)) ^ q := by exact_mod_cast hb
          unfold blockWeight
          omega
        have hsmall := Int.le_of_dvd (mul_pos hw (pow_pos (by omega) _)) hd'
        have hu : (2 : ℤ) ^ (k - j) ≤ 2 ^ (1 + ((L + 2) * q + 2 * (L + 1))) := by
          refine hsmall.trans ?_
          calc
            blockWeight q j * ((k : ℤ) - 1) ^ 2 ≤
                (2 * ((2 : ℤ) ^ (L + 2)) ^ q) * (2 ^ (2 * (L + 1))) :=
              mul_le_mul hwUp hsq.le (sq_nonneg _) (by positivity)
            _ = _ := by rw [← pow_mul, pow_add 2 1, pow_one, pow_add, mul_assoc]
        have he := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hu
        have hh := Nat.mul_le_mul_left (L + 2) hqUp
        have heq : (L + 2) * (L + 1) + 2 * (L + 1) = (L + 4) * (L + 1) := by ring
        omega
    refine ⟨q, by omega, hqUp, (r : ℤ) - k, ?_, ?_, ?_⟩
    · rw [← hn]
      push_cast
      ring
    · rw [abs_of_nonpos (by omega)]
      have hcast : ((k - r : ℕ) : ℤ) = (k : ℤ) - r := by omega
      have hh : ((k - r : ℕ) : ℤ) ≤ ((L : ℤ) + 4) * ((L : ℤ) + 1) := by exact_mod_cast hrBound
      change -((r : ℤ) - k) ≤ ((L : ℤ) + 4) * ((L : ℤ) + 1)
      omega
    · intro he
      exfalso
      apply hkEven
      apply Int.modEq_zero_iff_dvd.mpr
      rw [he, Nat.cast_pow, Nat.cast_ofNat]
      exact dvd_pow_self _ (by omega)

-- Write k = 2^a + b. Bounding the error in k * log(k / 2^a) gives the integer form below.
private lemma reduce_to_log_two {k a : ℕ} {n : ℕ} {s : ℤ} (hlarge : 2 ^ 54 ≤ k)
    (ha : 1 ≤ a) (ha' : a ≤ Nat.log 2 k + 1)
    (hs : |s| ≤ ((Nat.log 2 k : ℤ) + 4) * ((Nat.log 2 k : ℤ) + 1))
    (hn : (n : ℤ) = ((a : ℤ) + 1) * ((k : ℤ) + 1) + s)
    (hsign : k = 2 ^ a → 1 ≤ s)
    (hlog : |((n : ℝ) - (k : ℝ) - 3) * Real.log 2 - (k : ℝ) * Real.log k +
      2 * Real.log ((k : ℝ) - 1)| ≤ 1 / (k : ℝ)) :
    ∃ j b : ℤ, 0 < |j| ∧ |j| ≤ ((Nat.log 2 k : ℤ) + 5) ^ 2 ∧
      |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ 84 * ((Nat.log 2 k : ℝ) + 5) ^ 4 / 2 ^ (Nat.log 2 k) := by
  let L := Nat.log 2 k
  let U : ℝ := ((L : ℝ) + 5) ^ 2
  let P : ℝ := 2 ^ a
  let b : ℤ := (k : ℤ) - (2 : ℤ) ^ a
  let j : ℤ := 3 * (a : ℤ) + s - 2
  let x : ℝ := Real.log ((k : ℝ) / P)
  have hL : 54 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hlarge
  have hLR : (54 : ℝ) ≤ L := by exact_mod_cast hL
  have hk : 100 < k := by omega
  have hkR : (100 : ℝ) < k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by positivity
  have hP : 0 < P := by positivity
  have hU : 1 ≤ U := by dsimp [U]; nlinarith
  have hpowL : (2 : ℝ) ^ L ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hUk : 20 * U ≤ (k : ℝ) :=
    (polynomial_dyadic (d := 2) (start := 54) (by decide) le_rfl (by norm_num)
      (by norm_num) L hL).trans hpowL
  have hPu : P ≤ 2 * (k : ℝ) := by
    dsimp [P]
    calc
      (2 : ℝ) ^ a ≤ 2 ^ (L + 1) := pow_le_pow_right₀ (by norm_num) ha'
      _ ≤ _ := by rw [pow_succ']; gcongr
  have haR : (a : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast ha'
  have hsR : |(s : ℝ)| ≤ ((L : ℝ) + 4) * ((L : ℝ) + 1) := by exact_mod_cast hs
  have hj : |(j : ℝ)| ≤ U := by
    dsimp [j]
    push_cast
    have h := abs_le.mp hsR
    rw [abs_le]
    constructor <;> dsimp [U] <;> nlinarith only [h.1, h.2, haR, hLR, (by positivity : (0 : ℝ) ≤ a)]
  have hb : (b : ℝ) = (k : ℝ) - P := by
    dsimp [b, P]
    push_cast
    rfl
  have hx : x = Real.log k - (a : ℝ) * Real.log 2 := by
    dsimp [x, P]
    rw [Real.log_div hkpos.ne' (by positivity), Real.log_pow]
  have hnR : (n : ℝ) = ((a : ℝ) + 1) * ((k : ℝ) + 1) + (s : ℝ) := by exact_mod_cast hn
  have hjR : (j : ℝ) = 3 * (a : ℝ) + (s : ℝ) - 2 := by dsimp [j]; push_cast; rfl
  have hrel : ((n : ℝ) - (k : ℝ) - 3) * Real.log 2 - (k : ℝ) * Real.log k +
      2 * Real.log ((k : ℝ) - 1) = (j : ℝ) * Real.log 2 - ((k : ℝ) - 2) * x +
        2 * Real.log (1 - 1 / (k : ℝ)) := by
    have hv : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp
    rw [hv, Real.log_div (by linarith : ((k : ℝ) - 1) ≠ 0) hkpos.ne', hnR, hjR, hx]
    ring
  have hkInv : (1 : ℝ) / k ≤ 1 / 2 := (div_le_iff₀ hkpos).2 (by linarith)
  have hsmall := log_interval (div_nonneg one_pos.le hkpos.le) le_rfl hkInv
  rw [hrel, abs_le] at hlog
  have hy : |((k : ℝ) - 2) * x - (j : ℝ) * Real.log 2| ≤ 5 / (k : ℝ) := by
    rw [abs_le]
    rw [show 5 / (k : ℝ) = 5 * (1 / (k : ℝ)) by ring]
    constructor <;> linarith only [hlog.1, hlog.2, hsmall.1, hsmall.2,
      (by positivity : (0 : ℝ) ≤ 1 / k)]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at H
    exact H
  have hxmul : |((k : ℝ) - 2) * x| ≤ 2 * U := by
    have hjmul : |(j : ℝ) * Real.log 2| ≤ U := by
      rw [abs_mul, abs_of_nonneg hl2]
      exact (mul_le_of_le_one_right (abs_nonneg _) hl2').trans hj
    calc
      |((k : ℝ) - 2) * x| ≤ |((k : ℝ) - 2) * x - (j : ℝ) * Real.log 2| +
          |(j : ℝ) * Real.log 2| := by
        simpa only [sub_add_cancel] using abs_add_le
          (((k : ℝ) - 2) * x - (j : ℝ) * Real.log 2) ((j : ℝ) * Real.log 2)
      _ ≤ _ := by
        have hsmall : 5 / (k : ℝ) ≤ 1 := (div_le_iff₀ hkpos).2 (by linarith)
        linarith only [hy, hjmul, hsmall, hU]
  have hxabs : |x| ≤ 3 * U / (k : ℝ) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < (k : ℝ) - 2)] at hxmul
    apply (le_div_iff₀ hkpos).2
    have h1 := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ (3 / 2) * ((k : ℝ) - 2) by linarith) (abs_nonneg x)
    nlinarith only [hxmul, h1]
  have hxb : (b : ℝ) ≤ (k : ℝ) * x ∧ (k : ℝ) * x ≤ (k : ℝ) / P * (b : ℝ) := by
    have hpos := div_pos hkpos hP
    have hv := Real.one_sub_inv_le_log_of_pos hpos
    have hw := Real.log_le_sub_one_of_pos hpos
    rw [inv_div] at hv
    dsimp [x]
    rw [hb]
    constructor
    · calc
        (k : ℝ) - P = (k : ℝ) * (1 - P / (k : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hv hkpos.le
    · calc
        (k : ℝ) * Real.log ((k : ℝ) / P) ≤ (k : ℝ) * ((k : ℝ) / P - 1) :=
          mul_le_mul_of_nonneg_left hw hkpos.le
        _ = _ := by field_simp
  have hxk := (le_div_iff₀ hkpos).mp hxabs
  have hbAbs : |(b : ℝ)| ≤ 6 * U := by
    have hxk' : |(k : ℝ) * x| ≤ 3 * U := by rwa [abs_mul, abs_of_pos hkpos, mul_comm]
    rw [abs_le] at hxk' ⊢
    have hh := mul_le_mul_of_nonneg_left (hxk'.1.trans hxb.2) hP.le
    have hmul := mul_le_mul_of_nonneg_left hPu (by linarith : 0 ≤ 3 * U)
    have hr : P * ((k : ℝ) / P * b) = (k : ℝ) * b := by field_simp
    rw [hr] at hh
    refine ⟨?_, by linarith only [hxb.1, hxk'.2, hU]⟩
    apply le_of_mul_le_mul_left _ hkpos
    nlinarith only [hh, hmul]
  have hPl : (k : ℝ) / 2 ≤ P := by
    rw [abs_le] at hbAbs
    linarith only [hbAbs.2, hb, hUk, hU]
  have hxError : |(k : ℝ) * x - b| ≤ 72 * U ^ 2 / (k : ℝ) := by
    have he : (k : ℝ) / P * (b : ℝ) - b = (b : ℝ) ^ 2 / P := by
      rw [hb]
      field_simp
    rw [abs_of_nonneg (sub_nonneg.mpr hxb.1)]
    calc
      (k : ℝ) * x - b ≤ (k : ℝ) / P * b - b := sub_le_sub_right hxb.2 _
      _ = _ := he
      _ ≤ 72 * U ^ 2 / (k : ℝ) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg (b : ℝ)) hbAbs 2
        rw [sq_abs] at hsq
        have hprod := mul_le_mul_of_nonneg_left hPl (by positivity : 0 ≤ 72 * U ^ 2)
        have hprod' := mul_le_mul_of_nonneg_right hsq hkpos.le
        rw [div_le_div_iff₀ hP hkpos]
        nlinarith only [hprod, hprod']
  have hfinal : |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ 84 * U ^ 2 / (k : ℝ) := by
    have he : (b : ℝ) - (j : ℝ) * Real.log 2 =
        -((k : ℝ) * x - b) + ( ((k : ℝ) - 2) * x - (j : ℝ) * Real.log 2) + 2 * x := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have hsum := abs_add_le (-((k : ℝ) * x - b))
      (((k : ℝ) - 2) * x - (j : ℝ) * Real.log 2)
    rw [abs_neg] at hsum
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_left hxabs (by norm_num : (0 : ℝ) ≤ 2)
    have hU₂ : U ≤ U ^ 2 := by nlinarith only [hU, sq_nonneg (U - 1)]
    have hU₃ : 1 ≤ U ^ 2 := hU.trans hU₂
    calc
      _ ≤ (72 * U ^ 2 / (k : ℝ) + 5 / k) + 2 * (3 * U / k) :=
        add_le_add (hsum.trans (add_le_add hxError hy)) hh
      _ ≤ _ := by
        rw [← mul_div_assoc, ← add_div, ← add_div, div_le_div_iff_of_pos_right hkpos]
        nlinarith only [hU₂, hU₃]
  have hne : 0 < |j| := by
    by_contra! hnz
    have hj0 : j = 0 := abs_eq_zero.mp (le_antisymm hnz (abs_nonneg j))
    have hsm : (84 : ℝ) * U ^ 2 / (k : ℝ) < 1 := by
      apply (div_lt_iff₀ hkpos).2
      have h := polynomial_dyadic (d := 4) (start := 54) (by decide) le_rfl
        (by norm_num : (0 : ℝ) ≤ 85) (by norm_num) L hL
      dsimp [U]
      rw [← pow_mul]
      norm_num only [Nat.reduceMul, one_mul]
      have hpos : 0 < ((L : ℝ) + 5) ^ (4 : ℕ) := by positivity
      linarith only [hpos, h, hpowL]
    rw [hj0, Int.cast_zero, zero_mul, sub_zero] at hfinal
    have hb0 : b = 0 := by
      have hb' := hfinal.trans_lt hsm
      have hb'' : |b| < 1 := by exact_mod_cast hb'
      exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg b))
    have hkeq : k = 2 ^ a := by
      have he : (k : ℤ) = (2 : ℤ) ^ a := by
        dsimp [b] at hb0
        omega
      exact_mod_cast he
    have := hsign hkeq
    dsimp [j] at hj0
    omega
  refine ⟨j, b, hne, ?_, ?_⟩
  · dsimp [U] at hj
    exact_mod_cast hj
  · change _ ≤ 84 * ((L : ℝ) + 5) ^ 4 / 2 ^ L
    refine hfinal.trans ?_
    have hUeq : U ^ 2 = ((L : ℝ) + 5) ^ 4 := by dsimp [U]; rw [← pow_mul]
    rw [hUeq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpowL

private noncomputable def logKernel (m : ℕ) (x : ℝ) : ℝ :=
  (((x - 1) * (2 - x)) / x) ^ m / x

private noncomputable def logIntegral (m : ℕ) : ℝ :=
  ∫ x in (1 : ℝ)..2, logKernel m x

private lemma logKernel_continuous (m : ℕ) : ContinuousOn (logKernel m) (Set.Icc 1 2) := by
  have hn : ∀ x : ℝ, x ∈ Set.Icc 1 2 → x ≠ 0 := fun x hx => by
    have := hx.1
    positivity
  unfold logKernel
  exact (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
    |>.continuousOn.div
    continuous_id.continuousOn hn |>.pow m).div continuous_id.continuousOn hn

private lemma log_integral_bounds (m : ℕ) :
    (1 / 6 : ℝ) ^ m / 9 ≤ logIntegral m ∧ logIntegral m ≤ (7 / 40 : ℝ) ^ m := by
  let f := logKernel m
  have hc : ContinuousOn f (Set.Icc 1 2) := logKernel_continuous m
  have hf (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
      IntervalIntegrable f MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hc.mono (Set.Icc_subset_Icc ha hb)
  have hnonneg (x : ℝ) (hx : x ∈ Set.Icc 1 2) : 0 ≤ f x := by
    obtain ⟨h₁, h₂⟩ := hx
    dsimp [f, logKernel]
    exact div_nonneg (pow_nonneg (div_nonneg
      (mul_nonneg (by linarith) (by linarith)) (by linarith)) _) (by linarith)
  have hu : logIntegral m ≤ ∫ _ in (1 : ℝ)..2, (7 / 40 : ℝ) ^ m := by
    change (∫ x in (1 : ℝ)..2, f x) ≤ _
    apply intervalIntegral.integral_mono_on (by norm_num) (hf _ _ le_rfl (by norm_num) le_rfl)
      (intervalIntegrable_const)
    intro x hx
    obtain ⟨h₁, h₂⟩ := hx
    have hp : 0 < x := by linarith
    have hgeom : (x - 1) * (2 - x) / x ≤ 7 / 40 :=
      (div_le_iff₀ hp).2 (by nlinarith only [sq_nonneg (x - 113 / 80)])
    dsimp [f, logKernel]
    apply (div_le_iff₀ hp).2
    calc
      ((x - 1) * (2 - x) / x) ^ m ≤ (7 / 40 : ℝ) ^ m :=
        pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (by linarith)) hp.le) hgeom _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁
  have hm : (∫ _ in (4 / 3 : ℝ)..(3 / 2 : ℝ), (1 / 6 : ℝ) ^ m * (2 / 3)) ≤
      ∫ x in (4 / 3 : ℝ)..(3 / 2 : ℝ), f x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hf _ _ (by norm_num) (by norm_num) (by norm_num))
    intro x hx
    obtain ⟨h₁, h₂⟩ := hx
    have hp : 0 < x := by linarith
    have hgeom : 1 / 6 ≤ (x - 1) * (2 - x) / x := by
      apply (le_div_iff₀ hp).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    dsimp [f, logKernel]
    apply (le_div_iff₀ hp).2
    calc
      _ ≤ (1 / 6 : ℝ) ^ m := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hgeom _
  have h1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := f)
    (a := 1) (b := 4 / 3) (by norm_num)
    (fun x hx => hnonneg x ⟨hx.1, hx.2.trans (by norm_num)⟩)
  have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := f)
    (a := 3 / 2) (b := 2) (by norm_num)
    (fun x hx => hnonneg x ⟨(by norm_num : (1 : ℝ) ≤ 3 / 2).trans hx.1, hx.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf 1 (4 / 3) le_rfl (by norm_num) (by norm_num))
    ((hf (4 / 3) (3 / 2) (by norm_num) (by norm_num) (by norm_num)).trans
      (hf (3 / 2) 2 (by norm_num) (by norm_num) le_rfl))
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals
    (hf (4 / 3) (3 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hf (3 / 2) 2 (by norm_num) (by norm_num) le_rfl)
  norm_num only [intervalIntegral.integral_const, smul_eq_mul] at hm hu
  constructor
  · change _ ≤ ∫ x in (1 : ℝ)..2, f x
    linarith only [hm, h1, h2, hsplit, hsplit']
  · linarith only [hu]

private lemma lcm_bound {m : ℕ} (hm : 2560000 ≤ m) :
    (Nat.lcmUpto m : ℝ) ≤ 5 ^ m := by
  have hmR : (2560000 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ (m : ℝ) := by positivity
  let t : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
  have ht : 0 ≤ t := by positivity
  have htp (j : ℕ) : t ^ j = (m : ℝ) ^ ((1 / 4 : ℝ) * (j : ℝ)) :=
    (Real.rpow_mul_natCast h0 _ _).symm
  have ht4 : t ^ 4 = (m : ℝ) := by rw [htp]; norm_num
  have h40 : (40 : ℝ) ≤ t := by
    by_contra! h
    have hv := pow_lt_pow_left₀ h ht (by decide : 4 ≠ 0)
    norm_num at hv
    linarith only [hv, ht4, hmR]
  have hr : Real.sqrt (m : ℝ) = t ^ 2 := by rw [Real.sqrt_eq_rpow, htp]; norm_num
  have hlog : Real.log (m : ℝ) ≤ 4 * t := by
    have := Real.log_le_rpow_div h0 (by norm_num : (0 : ℝ) < 1 / 4)
    dsimp [t]
    linarith only [this]
  have hgap : Real.log 4 + 1 / 5 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (5 : ℝ) / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith only [h]
  have herror : 2 * Real.sqrt (m : ℝ) * Real.log m ≤ (m : ℝ) / 5 := by
    rw [hr]
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * t ^ 2)
    nlinarith only [ht4, h, mul_nonneg (sub_nonneg.mpr h40) (pow_nonneg ht 3)]
  have hp := Chebyshev.psi_le (show 1 ≤ (m : ℝ) by linarith)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hp
  apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos m) (by positivity)).mp
  rw [Real.log_pow]
  have hmGap := mul_le_mul_of_nonneg_right hgap h0
  linarith only [hp, hmGap, herror]

private lemma multiple_of_lcm {m e : ℕ} (he : 1 ≤ e) (he' : e ≤ m) :
    (e : ℤ) ∣ (Nat.lcmUpto m : ℤ) := by
  exact_mod_cast (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨he, he'⟩) :
    e ∣ Nat.lcmUpto m)

-- After multiplying by the lcm, every integrated monomial except `x⁻¹` is integral.
private lemma log_moment (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    ∃ A B : ℤ, (Nat.lcmUpto m : ℝ) *
        ((2 : ℝ) ^ (m - j) * (∫ x in (1 : ℝ)..2, x ^ ((i : ℤ) + j - m - 1))) =
        (A : ℝ) * Real.log 2 + (B : ℝ) ∧
      |(A : ℝ)| ≤ (Nat.lcmUpto m : ℝ) * (2 : ℝ) ^ (m - j) := by
  let e : ℤ := (i : ℤ) + j - m
  by_cases he : e = 0
  · refine ⟨(Nat.lcmUpto m : ℤ) * 2 ^ (m - j), 0, ?_, ?_⟩
    · change _ * (_ * (∫ x in (1 : ℝ)..2, x ^ (e - 1))) = _
      simp_rw [he, zero_sub, zpow_neg_one]
      rw [integral_inv_of_pos (by norm_num) (by norm_num), div_one]
      push_cast
      ring_nf
    · push_cast
      rw [abs_of_nonneg (by positivity)]
  · have hz : (0 : ℝ) ∉ Set.uIcc 1 2 := by norm_num [Set.uIcc]
    have hpow : (∫ x in (1 : ℝ)..2, x ^ (e - 1)) = ((2 : ℝ) ^ e - 1) / (e : ℝ) := by
      rw [integral_zpow (Or.inr ⟨by omega, hz⟩), sub_add_cancel, one_zpow]
      push_cast
      ring_nf
    by_cases he' : 0 < e
    · have hcast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he'.le
      obtain ⟨c, hc⟩ := multiple_of_lcm (e := e.toNat) (m := m) (by omega)
        (by dsimp [e] at *; omega)
      rw [hcast] at hc
      refine ⟨0, c * 2 ^ (m - j) * (2 ^ e.toNat - 1), ?_, by simp⟩
      change _ * (_ * (∫ x in (1 : ℝ)..2, x ^ (e - 1))) = _
      have hcR : (Nat.lcmUpto m : ℝ) = (e : ℝ) * c := by exact_mod_cast hc
      have hne : (e : ℝ) ≠ 0 := by exact_mod_cast he
      rw [hpow, hcR]
      push_cast
      rw [← zpow_natCast (2 : ℝ) e.toNat, hcast]
      field_simp
      ring
    · let l := (-e).toNat
      have hcast : (l : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      have hl : l ≤ m - j := by dsimp [e] at hcast; omega
      obtain ⟨c, hc⟩ := multiple_of_lcm (m := m) (e := l) (by omega) (by omega)
      refine ⟨0, c * 2 ^ (m - j - l) * (2 ^ l - 1), ?_, by simp⟩
      change _ * (_ * (∫ x in (1 : ℝ)..2, x ^ (e - 1))) = _
      have hne : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      have hcR : (Nat.lcmUpto m : ℝ) = (l : ℝ) * c := by exact_mod_cast hc
      have heR : (e : ℝ) = -(l : ℝ) := by exact_mod_cast (show e = -(l : ℤ) by omega)
      have hp : (2 : ℝ) ^ (m - j) = 2 ^ (m - j - l) * 2 ^ l := by
        rw [← pow_add, Nat.sub_add_cancel hl]
      have heq : e = -(l : ℤ) := by omega
      rw [hpow, hcR, hp, heR, heq, zpow_neg, zpow_natCast]
      push_cast
      field_simp
      ring

private lemma sum_log_forms {α : Type*} (s : Finset α) (f w : α → ℝ)
    (h : ∀ i ∈ s, ∃ A B : ℤ, f i = (A : ℝ) * Real.log 2 + B ∧ |(A : ℝ)| ≤ w i) :
    ∃ A B : ℤ, (∑ i ∈ s, f i) = (A : ℝ) * Real.log 2 + B ∧ |(A : ℝ)| ≤ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨A, B, h₁, h₂⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨C, D, h₃, h₄⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    refine ⟨A + C, B + D, ?_, ?_⟩
    · rw [Finset.sum_insert hi, h₁, h₃]
      push_cast
      ring
    · rw [Finset.sum_insert hi, Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add h₂ h₄)

private lemma log_integral_form (m : ℕ) :
    ∃ A B : ℤ, (Nat.lcmUpto m : ℝ) * logIntegral m =
      (A : ℝ) * Real.log 2 + B ∧ |(A : ℝ)| ≤ (Nat.lcmUpto m : ℝ) * 6 ^ m := by
  let R := Finset.range (m + 1)
  let C : ℕ → ℕ → ℤ := fun i j => (-1) ^ (m - i + j) * (m.choose i : ℤ) * (m.choose j : ℤ)
  let f : ℕ → ℕ → ℝ → ℝ := fun i j x =>
    (C i j : ℝ) * ((2 : ℝ) ^ (m - j) * x ^ ((i : ℤ) + j - m - 1))
  let d : ℝ := Nat.lcmUpto m
  have hExp (x : ℝ) (hx : x ≠ 0) : logKernel m x = ∑ i ∈ R, ∑ j ∈ R, f i j x := by
    unfold logKernel
    rw [div_pow, mul_pow, div_div, div_eq_mul_inv, sub_eq_add_neg x, sub_eq_neg_add (2 : ℝ) x,
      add_pow x (-1), add_pow (-x) 2, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f, C]
    push_cast
    rw [pow_add (-1 : ℝ), zpow_sub₀ hx, zpow_sub₀ hx, zpow_add₀ hx,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_one, div_div]
    rw [← neg_one_mul x, mul_pow]
    ring
  have hint (i j : ℕ) : IntervalIntegrable (f i j) MeasureTheory.volume 1 2 := by
    have h := (continuousOn_zpow₀ ((i : ℤ) + j - m - 1)).mono
      (fun (x : ℝ) (hx : x ∈ Set.uIcc 1 2) => by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.1])
    exact ((h.const_mul _).const_mul _).intervalIntegrable
  have hI : d * logIntegral m = ∑ i ∈ R, ∑ j ∈ R, d *
      ((C i j : ℝ) * ((2 : ℝ) ^ (m - j) * (∫ x in (1 : ℝ)..2, x ^ ((i : ℤ) + j - m - 1)))) := by
    have he : logIntegral m = ∫ x in (1 : ℝ)..2, ∑ i ∈ R, ∑ j ∈ R, f i j x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact hExp x (by linarith [hx.1])
    have hsum (i : ℕ) : IntervalIntegrable (fun x => ∑ j ∈ R, f i j x)
        MeasureTheory.volume 1 2 := by
      convert IntervalIntegrable.sum R (fun j _ => hint i j) using 1
      ext x
      simp only [Finset.sum_apply]
    rw [he, intervalIntegral.integral_finsetSum (fun i _ => hsum i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, intervalIntegral.integral_const_mul]
  have hterm (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) :
      ∃ A B : ℤ, d * ((C i j : ℝ) * ((2 : ℝ) ^ (m - j) *
        (∫ x in (1 : ℝ)..2, x ^ ((i : ℤ) + j - m - 1)))) = (A : ℝ) * Real.log 2 + B ∧
      |(A : ℝ)| ≤ (m.choose i : ℝ) * ((m.choose j : ℝ) * (d * 2 ^ (m - j))) := by
    obtain ⟨A, B, h, hA⟩ := log_moment m i j (by simpa [R, Nat.lt_succ_iff] using hi)
      (by simpa [R, Nat.lt_succ_iff] using hj)
    refine ⟨C i j * A, C i j * B, ?_, ?_⟩
    · push_cast
      linear_combination (C i j : ℝ) * h
    · rw [Int.cast_mul, abs_mul]
      have hc : |(C i j : ℝ)| = (m.choose i : ℝ) * (m.choose j : ℝ) := by
        simp [C, abs_mul, abs_pow]
      rw [hc]
      dsimp [d]
      calc
        _ ≤ ((m.choose i : ℝ) * (m.choose j : ℝ)) *
            ((Nat.lcmUpto m : ℝ) * 2 ^ (m - j)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        _ = _ := by ring
  obtain ⟨A, B, h, hA⟩ := sum_log_forms R _ _ (fun i hi =>
    sum_log_forms R _ _ (fun j hj => hterm i j hi hj))
  rw [hI]
  refine ⟨A, B, h, hA.trans (le_of_eq ?_)⟩
  have h2 : (∑ i ∈ R, (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
    simpa [R, show (1 : ℝ) + 1 = 2 by norm_num] using (add_pow (1 : ℝ) 1 m).symm
  have h3 : (∑ j ∈ R, (m.choose j : ℝ) * (2 : ℝ) ^ (m - j)) = (3 : ℝ) ^ m := by
    simpa [R, mul_comm, show (1 : ℝ) + 2 = 3 by norm_num] using (add_pow (1 : ℝ) 2 m).symm
  calc
    _ = d * (∑ i ∈ R, (m.choose i : ℝ)) *
        (∑ j ∈ R, (m.choose j : ℝ) * (2 : ℝ) ^ (m - j)) := by
      conv_rhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [h2, h3, mul_assoc d, ← mul_pow]; norm_num [d]

private lemma integral_separation {m : ℕ} (hm : 2560000 ≤ m) (b j : ℤ) (hj : j ≠ 0)
    (he : |(b : ℝ) - (j : ℝ) * Real.log 2| * (48 : ℝ) ^ m < 1 / 10)
    (hj' : |(j : ℝ)| * (7 / 8 : ℝ) ^ m ≤ 1 / 2) : False := by
  let d : ℝ := Nat.lcmUpto m
  let E : ℝ := (b : ℝ) - (j : ℝ) * Real.log 2
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Nat.lcmUpto_pos m
  have hI := log_integral_bounds m
  have hp : 0 < logIntegral m := (by positivity : 0 < (1 / 6 : ℝ) ^ m / 9).trans_le hI.1
  obtain ⟨A, B, hform, hA⟩ := log_integral_form m
  change d * logIntegral m = _ at hform
  change |(A : ℝ)| ≤ d * 6 ^ m at hA
  have hID : d * logIntegral m ≤ (7 / 8 : ℝ) ^ m := by
    calc
      _ ≤ (5 : ℝ) ^ m * (7 / 40 : ℝ) ^ m := mul_le_mul (lcm_bound hm) hI.2 hp.le (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hA' : |(A : ℝ)| ≤ (48 : ℝ) ^ m := by
    refine hA.trans ?_
    calc
      _ ≤ (5 : ℝ) ^ m * 6 ^ m := mul_le_mul_of_nonneg_right (lcm_bound hm) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  -- Eliminate log 2. The resulting integer has absolute value less than one, so it vanishes.
  have hcross : (A : ℝ) * E + (j : ℝ) * (d * logIntegral m) = (A * b + j * B : ℤ) := by
    rw [hform]
    dsimp [E]
    push_cast
    ring
  have habs1 : |(A : ℝ) * E| < 1 / 10 := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hA' (abs_nonneg E)).trans_lt he
  have habs2 : |(j : ℝ) * (d * logIntegral m)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (mul_pos hd hp)]
    exact (mul_le_mul_of_nonneg_left hID (abs_nonneg _)).trans hj'
  have hz : A * b + j * B = 0 := by
    have h := abs_add_le ((A : ℝ) * E) ((j : ℝ) * (d * logIntegral m))
    rw [hcross] at h
    have h' : |((A * b + j * B : ℤ) : ℝ)| < 1 := by linarith only [h, habs1, habs2]
    have h'' : |A * b + j * B| < 1 := by exact_mod_cast h'
    exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
  rw [hz, Int.cast_zero, add_eq_zero_iff_eq_neg] at hcross
  have hEqAbs := congrArg abs hcross
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (mul_pos hd hp)] at hEqAbs
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j| from lt_of_le_of_ne (abs_nonneg _) (Ne.symm (by
      intro h
      exact hj (abs_eq_zero.mp h))) |> Int.add_one_le_iff.mpr)
  have hmain : logIntegral m ≤ (6 : ℝ) ^ m * |E| := by
    have hsmall := mul_le_mul_of_nonneg_right hA (abs_nonneg E)
    rw [hEqAbs] at hsmall
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ |(j : ℝ)| * (d * logIntegral m) :=
        le_mul_of_one_le_left (mul_pos hd hp).le hj1
      _ ≤ _ := by linarith only [hsmall]
  have he' : |E| < (1 / 36 : ℝ) ^ m / 10 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (48 : ℝ) ^ m)
    refine he.trans_le ?_
    have hq : (1 : ℝ) ≤ (48 / 36 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [div_mul_eq_mul_div, ← mul_pow]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).2
    convert hq using 2
    norm_num
  have hh := mul_lt_mul_of_pos_left he' (by positivity : 0 < (6 : ℝ) ^ m)
  rw [← mul_div_assoc, ← mul_pow] at hh
  rw [show (6 : ℝ) * (1 / 36) = 1 / 6 by norm_num] at hh
  linarith only [hmain, hh, hI.1, (by positivity : 0 < (1 / 6 : ℝ) ^ m)]

private lemma rational_separation {p q u v : ℤ} {b j : ℤ} {δ ε : ℝ}
    (hq : 0 < q) (hbezout : p * u + q * v = 1) (hj : 0 < |j|) (hj' : |j| < q)
    (hδ : |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ δ)
    (hε : |Real.log 2 - (p : ℝ) / (q : ℝ)| ≤ ε)
    (h : (q : ℝ) * (δ + |(j : ℝ)| * ε) < 1) : False := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hjne : j ≠ 0 := by simpa [abs_pos] using hj
  have hn : q * b - p * j ≠ 0 := by
    intro he
    have hdiv : q ∣ j := by
      refine ⟨u * b + v * j, ?_⟩
      linear_combination -j * hbezout - u * he
    have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hjne
    have hle' : q ≤ |j| := by
      simpa [Int.natCast_natAbs, abs_of_pos hq] using (Int.ofNat_le.mpr hle)
    omega
  have h₁ : (1 : ℝ) ≤ |((q * b - p * j : ℤ) : ℝ)| := by
    have hh : (1 : ℤ) ≤ |q * b - p * j| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
    exact_mod_cast hh
  have h₂ : ((q * b - p * j : ℤ) : ℝ) =
      (q : ℝ) * (((b : ℝ) - (j : ℝ) * Real.log 2) +
        (j : ℝ) * (Real.log 2 - (p : ℝ) / (q : ℝ))) := by
    push_cast
    field_simp
    ring
  apply (not_lt_of_ge h₁)
  rw [h₂, abs_mul, abs_of_pos hqR]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le _ _) hqR.le) ?_
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add hδ (mul_le_mul_of_nonneg_left hε (abs_nonneg _))) hqR.le) h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
-- The two 42-term rational sums require normalizing large numerators and denominators.
private lemma log_two_near_rational :
    |Real.log 2 - 281788184111715588 / 406534415799078269| ≤ 2 / 10 ^ (36 : ℕ) := by
  have hr : (1 + 1 / 3 : ℝ) / (1 - 1 / 3) = 2 := by norm_num
  have h₁ := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 42
  have h₂ := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 42
  rw [hr] at h₁ h₂
  norm_num [Finset.sum_range_succ] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

private lemma log_two_separation {L : ℕ} (hL : 54 ≤ L) (b j : ℤ)
    (hj : 0 < |j|) (hbound : |j| ≤ ((L : ℤ) + 5) ^ 2)
    (he : |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ 84 * ((L : ℝ) + 5) ^ 4 / 2 ^ L) : False := by
  let X : ℝ := (L : ℝ) + 5
  have hjR : |(j : ℝ)| ≤ X ^ 2 := by dsimp [X]; exact_mod_cast hbound
  have hX : 0 ≤ X := by positivity
  change |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ 84 * X ^ 4 / 2 ^ L at he
  have herror {t : ℕ} {c : ℝ} (ht : 54 ≤ t) (htL : t ≤ L) (hc : 0 < c)
      (hinit : (84 / c) * ((t : ℝ) + 5) ^ 4 ≤ 2 ^ t) :
      |(b : ℝ) - (j : ℝ) * Real.log 2| ≤ c := by
    apply he.trans
    apply (div_le_iff₀ (by positivity)).2
    have h := polynomial_dyadic (d := 4) (by decide) ht (by positivity) hinit L htL
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (2 ^ L)] at h
  by_cases hsmall : L < 140
  · have hXR : X ≤ 144 := by dsimp [X]; exact_mod_cast (show L + 5 ≤ 144 by omega)
    have hjb := hjR.trans (pow_le_pow_left₀ hX hXR 2)
    have hjb' : |j| < 414355 := by
      exact_mod_cast (hjb.trans_lt (by norm_num : (144 : ℝ) ^ 2 < 414355))
    refine rational_separation (u := 36744) (v := -25469) (by norm_num) (by norm_num) hj hjb'
      (herror (t := 54) le_rfl hL (by norm_num : 0 < (1 : ℝ) / 10 ^ 7) (by norm_num))
      Real.log_two_near_10 ?_
    nlinarith only [hjb]
  by_cases hmid : L < 100000000
  · have hXR : X ≤ 100000004 := by dsimp [X]; exact_mod_cast (show L + 5 ≤ 100000004 by omega)
    have hjb := hjR.trans (pow_le_pow_left₀ hX hXR 2)
    have hjb' : |j| < 406534415799078269 := by
      exact_mod_cast (hjb.trans_lt (by norm_num : (100000004 : ℝ) ^ 2 < 406534415799078269))
    refine rational_separation (u := 34064805653815253) (v := -23611923995264527)
      (by norm_num) (by norm_num) hj hjb'
      (herror (t := 140) (by decide) (by omega) (by norm_num : 0 < (1 : ℝ) / 10 ^ 20)
        (by norm_num)) log_two_near_rational ?_
    nlinarith only [hjb]
  let m := L / 8
  let a := m / 8
  have hm : 2560000 ≤ m := by dsimp [m]; omega
  have ha : 100 ≤ a := by dsimp [a]; omega
  have hLm : 8 * m ≤ L := by dsimp [m]; omega
  have hXa : X ≤ 64 * ((a : ℝ) + 5) := by
    dsimp [X]
    exact_mod_cast (show L + 5 ≤ 64 * (a + 5) by dsimp [a, m]; omega)
  have hXm : X ≤ 8 * ((m : ℝ) + 5) := by
    dsimp [X]
    exact_mod_cast (show L + 5 ≤ 8 * (m + 5) by dsimp [m]; omega)
  have hExp : (48 : ℝ) ^ m ≤ 2 ^ (6 * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hE : |(b : ℝ) - (j : ℝ) * Real.log 2| * (48 : ℝ) ^ m < 1 / 10 := by
    have hPoly := polynomial_dyadic (d := 4) (start := 100) (C := 840 * 8 ^ 4)
      (by decide) (by decide) (by norm_num) (by norm_num) m (by omega)
    have h := pow_le_pow_left₀ hX hXm 4
    rw [mul_pow] at h
    have hPow2 : (2 : ℝ) ^ (m + 6 * m) < 2 ^ L :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hC : (840 : ℝ) * X ^ 4 ≤ 2 ^ m := by nlinarith only [h, hPoly]
    calc
      _ ≤ (84 * X ^ 4 / (2 : ℝ) ^ L) * 2 ^ (6 * m) :=
        mul_le_mul he hExp (by positivity) (by positivity)
      _ < _ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        rw [pow_add] at hPow2
        have hh := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (2 : ℝ) ^ (6 * m))
        linarith only [hPow2, hh]
  have hJ : |(j : ℝ)| * (7 / 8 : ℝ) ^ m ≤ 1 / 2 := by
    have hPoly := polynomial_dyadic (d := 2) (start := 100) (C := 2 * 64 ^ 2)
      (by decide) (by decide) (by norm_num) (by norm_num) a ha
    have h := pow_le_pow_left₀ hX hXa 2
    rw [mul_pow] at h
    have hC : 2 * |(j : ℝ)| ≤ (2 : ℝ) ^ a := by linarith only [hjR, h, hPoly]
    have hx : (7 / 8 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ a := by
      calc
        _ ≤ (7 / 8 : ℝ) ^ (8 * a) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [a]; omega)
        _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hp : 2 ^ a * (1 / 2 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
    have hh := mul_le_mul hC hx (by positivity) (by positivity)
    linarith only [hh, hp]
  exact integral_separation hm b j (abs_pos.mp hj) hE hJ

private lemma index_cutoff (k : ℕ) (hk : 100 < k) (hkmax : k < 2 * 10 ^ 16)
    (F : ℤ → ℤ) (hFzero : ∀ t : ℤ, 2 - (k : ℤ) ≤ t → t < 1 → F t = 0) (hFone : F 1 = 1)
    (hFrec : ∀ t : ℤ, 1 < t → F t = ∑ i ∈ Finset.range k, F (t - 1 - (i : ℤ)))
    (n : ℕ)
    (h7 : F n * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    2 * n < 3 * 10 ^ 18 := by
  have hu := (kGeneralizedFibonacci_discr_eq_index_bounds k hk F hFzero hFone hFrec n h7).2
  have hkR : (100 : ℝ) < k := by exact_mod_cast hk
  have hmax : (k : ℝ) < 2 * 10 ^ 16 := by exact_mod_cast hkmax
  have hpow : (k : ℝ) < 2 ^ (55 : ℕ) := hmax.trans (by norm_num)
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hpred := Real.log_nonneg (by linarith : 1 ≤ (k : ℝ) - 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : ((k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1)) / Real.log 2 <
      55 * (k : ℝ) := by
    apply (div_lt_iff₀ hlog2).2
    have hmul := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < k)
    norm_num at hmul
    linarith only [hmul, hpred]
  have hfinal : 2 * (n : ℝ) < 3 * 10 ^ 18 := by linarith only [hu, hquot, hmax]
  exact_mod_cast hfinal

/-- **Absolute bounds on solutions of Luca's discriminant equation.** Let $k > 100$ be a natural
number and let $F : \mathbb{Z} \to \mathbb{Z}$ satisfy $F(n) = 0$ for every integer $n$ with
$2 - k \le n \le 0$, $F(1) = 1$, and $F(n) = F(n-1) + F(n-2) + \cdots + F(n-k)$ for every
integer $n \ge 2$ (the $k$-generalized Fibonacci sequence). If a natural number $n$ satisfies
$F(n)\,(k-1)^2 = 2^{k+1} k^k - (k+1)^{k+1}$, then $k < 2 \cdot 10^{16}$ and
$n < 1.5 \cdot 10^{18}$.

The equation is the paper's equation (7) multiplied by $(k-1)^2$.

Source: Florian Luca, *On the Discriminant of the k-Generalized Fibonacci Polynomial, II*,
The Fibonacci Quarterly 62 (2024), no. 3, Lemma 2 (`fq-2024-luca02082024-lem-2`). Equation (7) is
written after
multiplying by `(k-1)^2`, as in `kGeneralizedFibonacci_discr_eq_index_bounds`; by Theorem 1
the hypotheses are never met. -/
public theorem kGeneralizedFibonacci_discr_eq_bounds (k : ℕ) (hk : 100 < k)
    (F : ℤ → ℤ) (hFzero : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0) (hFone : F 1 = 1)
    (hFrec : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ Finset.range k, F (n - 1 - (i : ℤ)))
    (n : ℕ)
    (h7 : F n * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    k < 2 * 10 ^ 16 ∧ 2 * n < 3 * 10 ^ 18
    := by
  have hkmax : k < 2 * 10 ^ 16 := by
    by_contra! h
    have hlarge : 2 ^ 54 ≤ k := (by norm_num : 2 ^ 54 ≤ 2 * 10 ^ 16).trans h
    obtain ⟨a, ha, ha', s, hs, hb, hp⟩ := solution_near_block k hk F hFzero hFone hFrec n h7
    obtain ⟨j, b, hj, hbound, herr⟩ :=
      reduce_to_log_two hlarge ha ha' hb hs hp (log_solution k hk F hFzero hFone hFrec n h7)
    have hL : 54 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hlarge
    exact log_two_separation hL b j hj hbound herr
  exact ⟨hkmax, index_cutoff k hk hkmax F hFzero hFone hFrec n h7⟩

end MetaMathlibExt
