/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Bilinear
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Logarithmic smoothing of a Dirichlet convolution

Integrating rectangular sums gives an exact nonnegative logarithmic weight on the hyperbola.
The variable endpoints are open on the first factor and closed on the second.
-/

open Finset MeasureTheory Real

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

/-- The nonnegative part of `log T - log k`, using the real logarithm with `log 0 = 0`. -/
@[expose] public def weight (T : ℝ) (k : ℕ) : ℝ := max (log T - log k) 0

private lemma expand (K : ℕ) (c d : ArithmeticFunction ℝ) (f : ℕ → ℝ)
    (hf : ∀ k, K < k → f k = 0) :
    ∑ k ∈ Ioc 0 K, (c * d) k * f k = box K K c d f := by
  simp only [ArithmeticFunction.mul_apply, sum_mul, sum_sigma']
  let A := Ioc 0 K ×ˢ Ioc 0 K
  have h : box K K c d f = ∑ x ∈ A.filter (fun x ↦ x.1 * x.2 ≤ K),
      c x.1 * d x.2 * f (x.1 * x.2) := by
    rw [sum_filter]
    unfold A
    rw [sum_product]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    dsimp
    split
    · rfl
    · rename_i hn
      rw [hf _ (not_le.mp hn), mul_zero]
  rw [h]
  refine sum_bij' (fun a _ ↦ a.2) (fun x _ ↦ ⟨x.1 * x.2, x⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m, n⟩ ha
    obtain ⟨hk, hx⟩ := mem_sigma.mp ha
    obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    change m * n = k at he
    subst k
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hk
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m n) hpos
    have hn := Nat.pos_of_dvd_of_pos (dvd_mul_left n m) hpos
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hm,
      (Nat.le_mul_of_pos_right _ hn).trans hle⟩, mem_Ioc.mpr ⟨hn,
      (Nat.le_mul_of_pos_left _ hm).trans hle⟩⟩, hle⟩
  · rintro ⟨m,n⟩ ha
    obtain ⟨h, he⟩ := mem_filter.mp ha
    obtain ⟨hm, hn⟩ := mem_product.mp h
    have hp := Nat.mul_pos (mem_Ioc.mp hm).1 (mem_Ioc.mp hn).1
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hp, he⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp.ne'⟩⟩
  · rintro ⟨k, x⟩ ha
    exact congrArg (fun n ↦ (⟨n, x⟩ : Σ _ : ℕ, ℕ × ℕ))
      (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
  · intros; rfl
  · rintro ⟨k, x⟩ ha
    exact congrArg (fun n ↦ c x.1 * d x.2 * f n)
      (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1.symm

private def strip (T : ℝ) (c d H : ℕ → ℝ) (m n : ℕ) : ℝ → ℝ :=
  (Set.Ioc (log m) (log T - log n)).indicator (fun _ ↦ c m * d n * H (m * n))

private lemma strip_integral (T : ℝ) (c d H : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ s in Set.Ioc 0 (log T), strip T c d H m n s) =
      c m * d n * (H (m * n) * weight T (m * n)) := by
  have hsub := Set.Ioc_subset_Ioc (log_natCast_nonneg m)
    (sub_le_self (log T) (log_natCast_nonneg n))
  rw [strip, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, volume_real_Ioc, smul_eq_mul, weight, Nat.cast_mul,
    log_mul (by positivity) (by positivity), show log T - (log m + log n) =
      log T - log n - log m by ring]
  ring

private lemma strip_sum {T X s : ℝ} (hT : 0 < T) (hTX : T ≤ X)
    (hs : s ∈ Set.Ioc 0 (log T)) (c d H : ℕ → ℝ) :
    ∃ M N : ℕ, (M : ℝ) ≤ X ∧ (N : ℝ) ≤ X ∧ (M : ℝ) * N ≤ X ∧
      (∑ m ∈ Ioc 0 ⌊X⌋₊, ∑ n ∈ Ioc 0 ⌊X⌋₊, strip T c d H m n s) = box M N c d H := by
  let M := ⌈exp s⌉₊ - 1
  let N := ⌊exp (log T - s)⌋₊
  have hceil := Nat.ceil_pos.mpr (exp_pos s)
  have hM : (M : ℝ) ≤ exp s := (Nat.lt_ceil.mp (show M < ⌈exp s⌉₊ by unfold M; omega)).le
  have hN : (N : ℝ) ≤ exp (log T - s) := Nat.floor_le (exp_pos _).le
  have hmX := hM.trans (((le_log_iff_exp_le hT).mp hs.2).trans hTX)
  have hnX := hN.trans (((le_log_iff_exp_le hT).mp (sub_le_self _ hs.1.le)).trans hTX)
  refine ⟨M, N, hmX, hnX, ?_, ?_⟩
  · refine (mul_le_mul hM hN (by positivity) (exp_pos _).le).trans ?_
    rwa [← exp_add, add_sub_cancel, exp_log hT]
  · have hm : (Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ log m < s) = Ioc 0 M := by
      ext m
      simp only [mem_filter, mem_Ioc]
      by_cases hp : 0 < m
      · rw [log_lt_iff_lt_exp (by positivity), ← Nat.lt_ceil]
        have : M ≤ ⌊X⌋₊ := Nat.le_floor hmX
        unfold M at *
        omega
      · simp [hp]
    have hn : (Ioc 0 ⌊X⌋₊).filter (fun n : ℕ ↦ s ≤ log T - log n) = Ioc 0 N := by
      ext n
      simp only [mem_filter, mem_Ioc]
      by_cases hp : 0 < n
      · rw [le_sub_comm, log_le_iff_le_exp (by positivity), ← Nat.le_floor_iff (exp_pos _).le]
        have : N ≤ ⌊X⌋₊ := Nat.le_floor hnX
        unfold N at *
        omega
      · simp [hp]
    unfold box
    rw [← hm, ← hn]
    simp only [sum_filter, strip, Set.indicator_apply, Set.mem_Ioc]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases h : log m < s <;> simp [h]

/-- Suppose the bilinear sums of real arithmetic functions `c,d` with kernel `H` have
absolute value at most `E ≥ 0` whenever `M,N ≤ X` and `MN ≤ X`. For `1 ≤ T ≤ X`, the
sum of `(c * d) k * H k * weight T k` over `1 ≤ k ≤ X`, with Dirichlet convolution,
has absolute value at most `E log X`. -/
public lemma convolution_le {X T E : ℝ} (hT : 1 ≤ T) (hTX : T ≤ X)
    (c d : ArithmeticFunction ℝ) (H : ℕ → ℝ) (hE : 0 ≤ E)
    (h : ∀ M N : ℕ, (M : ℝ) ≤ X → (N : ℝ) ≤ X → (M : ℝ) * N ≤ X → |box M N c d H| ≤ E) :
    |∑ k ∈ Ioc 0 ⌊X⌋₊, (c * d) k * (H k * weight T k)| ≤ E * log X := by
  have ht := zero_lt_one.trans_le hT
  have hfin : volume (Set.Ioc 0 (log T)) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hs (m n : ℕ) : IntegrableOn (strip T c d H m n) (Set.Ioc 0 (log T)) :=
    (integrableOn_const hfin.ne).indicator measurableSet_Ioc
  have hf (k : ℕ) (hk : ⌊X⌋₊ < k) : H k * weight T k = 0 := by
    have hk' := (Nat.floor_lt (ht.le.trans hTX)).mp hk
    rw [weight, max_eq_right (sub_nonpos.mpr (log_le_log ht (hTX.trans hk'.le))), mul_zero]
  let f := fun s ↦ ∑ m ∈ Ioc 0 ⌊X⌋₊, ∑ n ∈ Ioc 0 ⌊X⌋₊, strip T c d H m n s
  have hi : (∫ s in Set.Ioc 0 (log T), f s) = box ⌊X⌋₊ ⌊X⌋₊ c d (fun k ↦ H k * weight T k) := by
    unfold f
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hs i j))]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hs i j)]
    exact sum_congr rfl fun j hj ↦ strip_integral _ _ _ _ (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1
  rw [expand _ _ _ _ hf, ← hi, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := E) hfin ?_).trans ?_
  · intro s hs'
    obtain ⟨M, N, hm, hn, hmn, he⟩ := strip_sum ht hTX hs' c d H
    rw [Real.norm_eq_abs, show f s = _ from he]
    exact h M N hm hn hmn
  · rw [volume_real_Ioc, sub_zero, max_eq_left (log_nonneg hT)]
    exact mul_le_mul_of_nonneg_left (log_le_log ht hTX) hE

end

end MetaMathlibExt.SmoothShiftedPrimes
