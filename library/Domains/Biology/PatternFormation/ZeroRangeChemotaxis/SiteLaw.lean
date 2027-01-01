/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Lattice

import Mathlib.Tactic

/-!
# One-site laws of the zero-range process

Summability, linear bounds, monotonicity and continuity of the mean `siteMean` of the one-site
marginal, its uniform approximation by truncated sums, and exponential tails.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

/-- Unnormalised one-site weight `ψ ^ n / g(n)!`. -/
noncomputable def siteWt (g : ℕ → ℝ) (ψ : ℝ) (n : ℕ) : ℝ := ψ ^ n / rateFact g n

/-- Truncated partition function: the sum of `ψ ^ n / g(n)!` over `n ≤ n₀`. -/
noncomputable def partTrunc (g : ℕ → ℝ) (n₀ : ℕ) (ψ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (n₀ + 1), siteWt g ψ n

/-- Truncated first moment: the sum of `n ψ ^ n / g(n)!` over `n ≤ n₀`. -/
noncomputable def momTrunc (g : ℕ → ℝ) (n₀ : ℕ) (ψ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (n₀ + 1), (n : ℝ) * siteWt g ψ n

variable {g : ℕ → ℝ} {gs g0 : ℝ}

private theorem rateFact_pos (hg : IsRate g gs g0) (n : ℕ) : 0 < rateFact g n := by
  induction n with
  | zero => simp [rateFact]
  | succ n ih => exact mul_pos ih (hg.pos n.succ_ne_zero)

private theorem rateFact_ge (hg : IsRate g gs g0) (n : ℕ) : g0 ^ n * n ! ≤ rateFact g n := by
  induction n with
  | zero => simp [rateFact]
  | succ n ih =>
    have h1 := hg.lin (n + 1)
    have h0 : 0 ≤ g0 ^ n * (n ! : ℝ) := by have := hg.slope_pos; positivity
    calc g0 ^ (n + 1) * ((n + 1) ! : ℕ) = (g0 ^ n * n !) * (g0 * ((n + 1 : ℕ) : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ rateFact g n * g (n + 1) :=
          mul_le_mul ih h1 (by have := hg.slope_pos; positivity) (rateFact_pos hg n).le

/-- Under `IsRate`, the one-site weights at a fugacity `ψ ≥ 0` are nonnegative. -/
theorem siteWt_nonneg (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) (n : ℕ) : 0 ≤ siteWt g ψ n :=
  div_nonneg (pow_nonneg hψ n) (rateFact_pos hg n).le

/-- Under `IsRate`, the one-site weights at a fugacity `ψ > 0` are positive. -/
theorem siteWt_pos (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 < ψ) (n : ℕ) : 0 < siteWt g ψ n :=
  div_pos (pow_pos hψ n) (rateFact_pos hg n)

/-- The one-site weight of the occupation number `0` is `1`. -/
theorem siteWt_zero (ψ : ℝ) : siteWt g ψ 0 = 1 := by simp [siteWt, rateFact]

/-- Under `IsRate`, the one-site weights `w` at `ψ` satisfy `g (n + 1) * w (n + 1) = ψ * w n`. -/
theorem siteWt_succ (hg : IsRate g gs g0) (ψ : ℝ) (n : ℕ) :
    g (n + 1) * siteWt g ψ (n + 1) = ψ * siteWt g ψ n := by
  have h1 := (rateFact_pos hg n).ne'
  have h2 := (hg.pos n.succ_ne_zero).ne'
  simp only [siteWt, rateFact]
  field_simp
  ring

private theorem siteWt_le_pow_div_factorial (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) (n : ℕ) :
    siteWt g ψ n ≤ (ψ / g0) ^ n / n ! := by
  have h0 := hg.slope_pos
  rw [siteWt, div_pow, div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg hψ n) (by positivity) (rateFact_ge hg n)

private theorem siteWt_mono (hg : IsRate g gs g0) {ψ ψ' : ℝ} (hψ : 0 ≤ ψ) (h : ψ ≤ ψ') (n : ℕ) :
    siteWt g ψ n ≤ siteWt g ψ' n :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hψ h n) (rateFact_pos hg n).le

/-- Under `IsRate`, the one-site weights at a fugacity `ψ ≥ 0` are summable. -/
theorem summable_siteWt (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : Summable (siteWt g ψ) :=
  Summable.of_nonneg_of_le (siteWt_nonneg hg hψ) (siteWt_le_pow_div_factorial hg hψ)
    (Real.summable_pow_div_factorial _)

private theorem exp_mul_siteWt (γ ψ : ℝ) (n : ℕ) :
    Real.exp (γ * n) * siteWt g ψ n = siteWt g (Real.exp γ * ψ) n := by
  rw [siteWt, siteWt, mul_pow, ← Real.exp_nat_mul, mul_comm γ, mul_div_assoc]

private theorem summable_mul_siteWt (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Summable fun n : ℕ => (n : ℝ) * siteWt g ψ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg n.cast_nonneg (siteWt_nonneg hg hψ n))
    (fun n => ?_) (summable_siteWt hg (ψ := Real.exp 1 * ψ) (by positivity))
  rw [← exp_mul_siteWt, one_mul]
  exact mul_le_mul_of_nonneg_right ((by linarith : (n : ℝ) ≤ n + 1).trans (Real.add_one_le_exp _))
    (siteWt_nonneg hg hψ n)

private theorem partFun_eq (ψ : ℝ) : partFun g ψ = ∑' n, siteWt g ψ n := rfl

/-- Under `IsRate` and for `ψ ≥ 0`, the truncated partition function is at most `partFun g ψ`. -/
theorem partTrunc_le_partFun (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) (n₀ : ℕ) :
    partTrunc g n₀ ψ ≤ partFun g ψ :=
  (summable_siteWt hg hψ).sum_le_tsum _ fun n _ => siteWt_nonneg hg hψ n

/-- Under `IsRate` and for `ψ ≥ 0`, the truncated partition function is at least `1`. -/
theorem one_le_partTrunc (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) (n₀ : ℕ) :
    1 ≤ partTrunc g n₀ ψ := by
  rw [← siteWt_zero (g := g) ψ]
  exact Finset.single_le_sum (f := siteWt g ψ) (fun n _ => siteWt_nonneg hg hψ n)
    (Finset.mem_range.2 n₀.succ_pos)

/-- Under `IsRate` and for `ψ ≥ 0`, the partition function is at least `1`. -/
theorem one_le_partFun (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : 1 ≤ partFun g ψ :=
  (one_le_partTrunc hg hψ 0).trans (partTrunc_le_partFun hg hψ 0)

/-- Under `IsRate` and for `ψ ≥ 0`, the partition function is positive. -/
theorem partFun_pos (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : 0 < partFun g ψ :=
  one_pos.trans_le (one_le_partFun hg hψ)

private theorem siteMean_eq (ψ : ℝ) :
    siteMean g ψ = (∑' n : ℕ, (n : ℝ) * siteWt g ψ n) / partFun g ψ := by
  rw [siteMean, ← tsum_div_const]
  exact tsum_congr fun n => by rw [siteWt, mul_div_assoc]

/-- Under `IsRate`, the one-site mean at a fugacity `ψ ≥ 0` is nonnegative. -/
theorem siteMean_nonneg (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : 0 ≤ siteMean g ψ := by
  rw [siteMean_eq]
  exact div_nonneg (tsum_nonneg fun n => mul_nonneg n.cast_nonneg (siteWt_nonneg hg hψ n))
    (partFun_pos hg hψ).le

private theorem summable_rate_mul_siteWt (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Summable fun n : ℕ => g n * siteWt g ψ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hg.nonneg n) (siteWt_nonneg hg hψ n))
    (fun n => ?_) ((summable_mul_siteWt hg hψ).mul_left gs)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg.le_mul n) (siteWt_nonneg hg hψ n)

private theorem tsum_rate_mul_siteWt (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ∑' n : ℕ, g n * siteWt g ψ n = ψ * partFun g ψ := by
  rw [(summable_rate_mul_siteWt hg hψ).tsum_eq_zero_add, hg.zero, zero_mul, zero_add, partFun_eq,
    ← tsum_mul_left]
  exact tsum_congr fun n => siteWt_succ hg ψ n

/-- Under `IsRate`, the one-site mean at a fugacity `ψ ≥ 0` is at most `ψ / g0`. -/
theorem siteMean_le (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : siteMean g ψ ≤ ψ / g0 := by
  have hZ := partFun_pos hg hψ
  rw [siteMean_eq, div_le_div_iff₀ hZ hg.slope_pos, ← tsum_rate_mul_siteWt hg hψ, ← tsum_mul_right]
  refine (Summable.tsum_le_tsum (fun n => ?_) ((summable_mul_siteWt hg hψ).mul_right g0)
    (summable_rate_mul_siteWt hg hψ))
  rw [mul_right_comm, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (hg.lin n) (siteWt_nonneg hg hψ n)

/-- Under `IsRate`, the one-site mean at a fugacity `ψ ≥ 0` is at least `ψ / gs`. -/
theorem le_siteMean (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) : ψ / gs ≤ siteMean g ψ := by
  have hZ := partFun_pos hg hψ
  rw [siteMean_eq, div_le_div_iff₀ hg.lip_pos hZ, ← tsum_rate_mul_siteWt hg hψ, ← tsum_mul_right]
  refine (Summable.tsum_le_tsum (fun n => ?_) (summable_rate_mul_siteWt hg hψ)
    ((summable_mul_siteWt hg hψ).mul_right gs))
  rw [mul_right_comm, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (hg.le_mul n) (siteWt_nonneg hg hψ n)

private theorem momTrunc_nonneg (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) (n₀ : ℕ) :
    0 ≤ momTrunc g n₀ ψ :=
  Finset.sum_nonneg fun n _ => mul_nonneg n.cast_nonneg (siteWt_nonneg hg hψ n)

-- The truncated mean is monotone in the fugacity.
private theorem momTrunc_mul_partTrunc_le (hg : IsRate g gs g0) {ψ ψ' : ℝ} (hψ : 0 ≤ ψ) (h : ψ ≤ ψ')
    (n₀ : ℕ) :
    momTrunc g n₀ ψ * partTrunc g n₀ ψ' ≤ momTrunc g n₀ ψ' * partTrunc g n₀ ψ := by
  have hψ' := hψ.trans h
  have key : ∑ n ∈ Finset.range (n₀ + 1), ∑ k ∈ Finset.range (n₀ + 1),
      ((n : ℝ) - k) * (siteWt g ψ n * siteWt g ψ' k - siteWt g ψ' n * siteWt g ψ k) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ => Finset.sum_nonpos fun k _ => ?_
    have aux : ∀ {n k : ℕ}, k ≤ n → siteWt g ψ n * siteWt g ψ' k ≤
        siteWt g ψ' n * siteWt g ψ k := by
      intro n k hkn
      have h1 := rateFact_pos hg n
      have h2 := rateFact_pos hg k
      rw [siteWt, siteWt, siteWt, siteWt, div_mul_div_comm, div_mul_div_comm]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [pow_add, pow_add]
      have h3 := pow_le_pow_left₀ hψ h j
      have h4 : 0 ≤ ψ ^ k * ψ' ^ k := by positivity
      nlinarith
    rcases le_total k n with hkn | hkn
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Nat.cast_le.2 hkn))
        (sub_nonpos.2 (aux hkn))
    · refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Nat.cast_le.2 hkn)) (sub_nonneg.2 ?_)
      have := aux hkn
      linarith [mul_comm (siteWt g ψ k) (siteWt g ψ' n), mul_comm (siteWt g ψ' k) (siteWt g ψ n)]
  have e1 : ∑ n ∈ Finset.range (n₀ + 1), ∑ k ∈ Finset.range (n₀ + 1),
      ((n : ℝ) - k) * (siteWt g ψ n * siteWt g ψ' k - siteWt g ψ' n * siteWt g ψ k) =
      2 * (momTrunc g n₀ ψ * partTrunc g n₀ ψ' - momTrunc g n₀ ψ' * partTrunc g n₀ ψ) := by
    simp only [momTrunc, partTrunc, Finset.sum_mul_sum]
    have h1 : ∀ a b : ℕ → ℝ, ∑ n ∈ Finset.range (n₀ + 1), ∑ k ∈ Finset.range (n₀ + 1),
        (k : ℝ) * (a n * b k) = ∑ n ∈ Finset.range (n₀ + 1), ∑ k ∈ Finset.range (n₀ + 1),
        (n : ℝ) * b n * a k := by
      intro a b
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 := h1 (siteWt g ψ) (siteWt g ψ')
    have h3 := h1 (siteWt g ψ') (siteWt g ψ)
    rw [two_mul]
    simp only [← Finset.sum_sub_distrib, sub_mul, mul_sub] at h2 h3 ⊢
    simp only [Finset.sum_sub_distrib] at h2 h3 ⊢
    rw [h2, h3]
    simp only [mul_assoc]
    ring
  rw [e1] at key
  linarith

private theorem tendsto_partTrunc (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Tendsto (fun n₀ => partTrunc g n₀ ψ) atTop (𝓝 (partFun g ψ)) :=
  ((summable_siteWt hg hψ).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

private theorem tendsto_momTrunc (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    Tendsto (fun n₀ => momTrunc g n₀ ψ) atTop (𝓝 (∑' n : ℕ, (n : ℝ) * siteWt g ψ n)) :=
  ((summable_mul_siteWt hg hψ).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- Under `IsRate`, the one-site mean is nondecreasing in the fugacity on `[0, ∞)`. -/
theorem siteMean_mono (hg : IsRate g gs g0) {ψ ψ' : ℝ} (hψ : 0 ≤ ψ) (h : ψ ≤ ψ') :
    siteMean g ψ ≤ siteMean g ψ' := by
  have hψ' := hψ.trans h
  rw [siteMean_eq, siteMean_eq, div_le_div_iff₀ (partFun_pos hg hψ) (partFun_pos hg hψ')]
  exact le_of_tendsto_of_tendsto' ((tendsto_momTrunc hg hψ).mul (tendsto_partTrunc hg hψ'))
    ((tendsto_momTrunc hg hψ').mul (tendsto_partTrunc hg hψ))
    fun n₀ => momTrunc_mul_partTrunc_le hg hψ h n₀

/-- Under `IsRate`, the truncated one-site means converge to the mean uniformly on `[0, A]`. -/
theorem exists_abs_momTrunc_div_sub_siteMean_le (hg : IsRate g gs g0) {A : ℝ} (hA : 0 ≤ A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∀ ψ ∈ Icc 0 A,
      |momTrunc g n₀ ψ / partTrunc g n₀ ψ - siteMean g ψ| ≤ ε := by
  set SA := ∑' n : ℕ, (n : ℝ) * siteWt g A n
  have hSA : 0 ≤ SA := tsum_nonneg fun n => mul_nonneg n.cast_nonneg (siteWt_nonneg hg hA n)
  have h1 := (tendsto_partTrunc hg hA).const_sub (partFun g A)
  have h2 := (tendsto_momTrunc hg hA).const_sub SA
  rw [sub_self] at h1 h2
  have h3 : Tendsto (fun n₀ => (SA - momTrunc g n₀ A) + SA * (partFun g A - partTrunc g n₀ A))
      atTop (𝓝 0) := by simpa using h2.add (h1.const_mul SA)
  obtain ⟨n₁, hn₁⟩ := (h3.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨n₁, fun n₀ hn₀ ψ hψ => ?_⟩
  refine le_trans ?_ (hn₁ n₀ hn₀).le
  have hψ0 := hψ.1
  have hZ := partFun_pos hg hψ0
  have hZt := one_pos.trans_le (one_le_partTrunc hg hψ0 n₀)
  have hZ1 := one_le_partFun hg hψ0
  have hZt1 := one_le_partTrunc hg hψ0 n₀
  -- tails are monotone in the fugacity
  have tail1 : partFun g ψ - partTrunc g n₀ ψ ≤ partFun g A - partTrunc g n₀ A := by
    rw [partFun_eq, partFun_eq, partTrunc, partTrunc,
      ← (summable_siteWt hg hψ0).sum_add_tsum_nat_add (n₀ + 1),
      ← (summable_siteWt hg hA).sum_add_tsum_nat_add (n₀ + 1), add_sub_cancel_left,
      add_sub_cancel_left]
    exact Summable.tsum_le_tsum (fun n => siteWt_mono hg hψ0 hψ.2 _)
      ((summable_nat_add_iff _).2 (summable_siteWt hg hψ0))
      ((summable_nat_add_iff _).2 (summable_siteWt hg hA))
  have tail2 : (∑' n : ℕ, (n : ℝ) * siteWt g ψ n) - momTrunc g n₀ ψ ≤ SA - momTrunc g n₀ A := by
    rw [momTrunc, momTrunc,
      ← (summable_mul_siteWt hg hψ0).sum_add_tsum_nat_add (n₀ + 1), add_sub_cancel_left]
    simp only [SA]
    rw [← (summable_mul_siteWt hg hA).sum_add_tsum_nat_add (n₀ + 1), add_sub_cancel_left]
    exact Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (siteWt_mono hg hψ0 hψ.2 _) (Nat.cast_nonneg _))
      ((summable_nat_add_iff (n₀ + 1)).2 (summable_mul_siteWt hg hψ0))
      ((summable_nat_add_iff (n₀ + 1)).2 (summable_mul_siteWt hg hA))
  have p1 : 0 ≤ partFun g ψ - partTrunc g n₀ ψ := sub_nonneg.2 (partTrunc_le_partFun hg hψ0 n₀)
  have p2 : 0 ≤ (∑' n : ℕ, (n : ℝ) * siteWt g ψ n) - momTrunc g n₀ ψ :=
    sub_nonneg.2 ((summable_mul_siteWt hg hψ0).sum_le_tsum _
      fun n _ => mul_nonneg n.cast_nonneg (siteWt_nonneg hg hψ0 n))
  have p3 : ∑' n : ℕ, (n : ℝ) * siteWt g ψ n ≤ SA :=
    Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (siteWt_mono hg hψ0 hψ.2 _)
      (Nat.cast_nonneg _)) (summable_mul_siteWt hg hψ0) (summable_mul_siteWt hg hA)
  have p4 := momTrunc_nonneg hg hψ0 n₀
  rw [siteMean_eq]
  set S := ∑' n : ℕ, (n : ℝ) * siteWt g ψ n
  set St := momTrunc g n₀ ψ
  set Z := partFun g ψ
  set Zt := partTrunc g n₀ ψ
  have e : St / Zt - S / Z = (St * (Z - Zt) - (S - St) * Zt) / (Zt * Z) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hZt hZ), div_le_iff₀ (mul_pos hZt hZ)]
  have q1 : |St * (Z - Zt) - (S - St) * Zt| ≤ St * (Z - Zt) + (S - St) * Zt := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg p4 p1, mul_nonneg p2 hZt.le]
  refine q1.trans ?_
  have q2 : St * (Z - Zt) ≤ SA * (partFun g A - partTrunc g n₀ A) * (Zt * Z) := by
    have : St * (Z - Zt) ≤ SA * (partFun g A - partTrunc g n₀ A) :=
      mul_le_mul (by linarith) tail1 p1 hSA
    refine this.trans (le_mul_of_one_le_right (mul_nonneg hSA (p1.trans tail1)) ?_)
    exact one_le_mul_of_one_le_of_one_le hZt1 hZ1
  have q3 : (S - St) * Zt ≤ (SA - momTrunc g n₀ A) * (Zt * Z) := by
    rw [mul_comm Zt Z, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hZt.le
    exact tail2.trans (le_mul_of_one_le_right (p2.trans tail2) hZ1)
  linarith

private theorem continuous_partTrunc (n₀ : ℕ) : Continuous (partTrunc g n₀) := by
  unfold partTrunc siteWt; fun_prop

private theorem continuous_momTrunc (n₀ : ℕ) : Continuous (momTrunc g n₀) := by
  unfold momTrunc siteWt; fun_prop

/-- Under `IsRate`, the one-site mean is continuous in the fugacity on `[0, ∞)`. -/
theorem continuousOn_siteMean (hg : IsRate g gs g0) : ContinuousOn (siteMean g) (Ici 0) := by
  have h : ∀ A : ℝ, 0 ≤ A → ContinuousOn (siteMean g) (Icc 0 A) := by
    intro A hA
    have h1 : TendstoUniformlyOn (fun n₀ ψ => momTrunc g n₀ ψ / partTrunc g n₀ ψ) (siteMean g)
        atTop (Icc 0 A) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := exists_abs_momTrunc_div_sub_siteMean_le hg hA (half_pos hε)
      filter_upwards [eventually_ge_atTop n₁] with n₀ hn₀ ψ hψ
      rw [dist_comm, Real.dist_eq]
      exact (hn₁ n₀ hn₀ ψ hψ).trans_lt (half_lt_self hε)
    refine h1.continuousOn (Eventually.of_forall fun n₀ => ?_).frequently
    exact (continuous_momTrunc n₀).continuousOn.div (continuous_partTrunc n₀).continuousOn
      fun ψ hψ => (one_pos.trans_le (one_le_partTrunc hg hψ.1 n₀)).ne'
  intro ψ hψ
  have h2 := h (ψ + 1) (by have : (0 : ℝ) ≤ ψ := hψ; linarith) ψ
    ⟨hψ, by linarith⟩
  refine h2.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-- Under `IsRate`, for `ψ ∈ [0, A]`, exponential moments above a high level are at most `1 + ε`. -/
theorem exists_sum_siteWt_mul_exp_le (hg : IsRate g gs g0) (γ : ℝ) {A : ℝ} (hA : 0 ≤ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ψ ∈ Icc 0 A, ∀ Q : ℕ,
      ∑ n ∈ Finset.range (Q + 1), siteWt g ψ n / partFun g ψ *
        Real.exp (γ * if n₁ < n then (n : ℝ) else 0) ≤ 1 + ε := by
  have hA' : 0 ≤ Real.exp γ * A := by positivity
  have hs := summable_siteWt hg hA'
  have h1 := (tendsto_partTrunc hg hA').const_sub (partFun g (Real.exp γ * A))
  rw [sub_self] at h1
  obtain ⟨n₁, hn₁⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  refine ⟨n₁, fun ψ hψ Q => ?_⟩
  have hZ := partFun_pos hg hψ.1
  have hterm : ∀ n : ℕ, siteWt g ψ n * Real.exp (γ * if n₁ < n then (n : ℝ) else 0) ≤
      siteWt g ψ n + if n₁ < n then siteWt g (Real.exp γ * A) n else 0 := by
    intro n
    split_ifs with h
    · rw [mul_comm, exp_mul_siteWt]
      have := siteWt_mono hg (mul_nonneg (Real.exp_pos γ).le hψ.1)
        (mul_le_mul_of_nonneg_left hψ.2 (Real.exp_pos γ).le) n
      linarith [siteWt_nonneg hg hψ.1 n]
    · simp
  have hs2 : Summable fun n => if n₁ < n then siteWt g (Real.exp γ * A) n else 0 :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [siteWt_nonneg hg hA'])
      (fun n => by split_ifs <;> simp [siteWt_nonneg hg hA']) hs
  have h2 : ∑' n, (if n₁ < n then siteWt g (Real.exp γ * A) n else 0) =
      partFun g (Real.exp γ * A) - partTrunc g n₁ (Real.exp γ * A) := by
    rw [partFun_eq, partTrunc, ← hs.sum_add_tsum_nat_add (n₁ + 1), add_sub_cancel_left,
      ← hs2.sum_add_tsum_nat_add (n₁ + 1)]
    have : ∑ i ∈ Finset.range (n₁ + 1), (if n₁ < i then siteWt g (Real.exp γ * A) i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega)
    rw [this, zero_add]
    exact tsum_congr fun n => ite_eq_left (by omega)
  calc ∑ n ∈ Finset.range (Q + 1), siteWt g ψ n / partFun g ψ *
        Real.exp (γ * if n₁ < n then (n : ℝ) else 0)
      = (∑ n ∈ Finset.range (Q + 1), siteWt g ψ n *
          Real.exp (γ * if n₁ < n then (n : ℝ) else 0)) / partFun g ψ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (partFun g ψ + ε) / partFun g ψ := by
        refine div_le_div_of_nonneg_right ?_ hZ.le
        refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
        rw [Finset.sum_add_distrib]
        refine add_le_add
          ((summable_siteWt hg hψ.1).sum_le_tsum _ fun n _ => siteWt_nonneg hg hψ.1 n) ?_
        refine (hs2.sum_le_tsum _ fun n _ => ?_).trans (h2.le.trans hn₁.le)
        split_ifs <;> simp [siteWt_nonneg hg hA']
    _ ≤ 1 + ε := by
        rw [add_div, div_self hZ.ne']
        exact add_le_add_right (div_le_self hε.le (one_le_partFun hg hψ.1)) _

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
