/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Generalized Grönwall inequality

Proves the integral form of the generalized Grönwall inequality and its exponential corollary
for nondecreasing forcing on `[0, T]`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.4, Lemma 2.7, equations
  (2.34)–(2.36), p. 42; proof on p. 43 and Problem 2.11, p. 48)][teschl2012ode]
-/

namespace WantedExt.Analysis.GeneralizedGronwallWanted

open MeasureTheory Filter Topology

private lemma uIcc_sub_left {a b c : ℝ} (h : c ∈ Set.Icc a b) : Set.uIcc a c ⊆ Set.uIcc a b :=
  Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl h))

private lemma uIcc_sub_right {a b c : ℝ} (h : c ∈ Set.Icc a b) : Set.uIcc c b ⊆ Set.uIcc a b :=
  Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl h))

private lemma continuousOn_primitive_uIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun s ↦ ∫ r in a..s, f r) (Set.uIcc a b) := by
  refine intervalIntegral.continuousOn_primitive_interval ?_
  rw [Set.uIcc_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf

/-- Fubini swap on the triangle `a ≤ u ≤ s ≤ b` for interval-integrable functions `f, g`. -/
private lemma fubini_triangle {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ s in a..b, f s * ∫ u in a..s, g u = ∫ u in a..b, g u * ∫ s in u..b, f s := by
  have hf' : IntegrableOn f (Set.Ioc a b) volume := hf.1
  have hg' : IntegrableOn g (Set.Ioc a b) volume := hg.1
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
    hf'.mul_prod hg'
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hind : Integrable (tri.indicator fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
    hprod.indicator htri_meas
  have hlhs : ∫ s in a..b, f s * ∫ u in a..s, g u =
      ∫ s in Set.Ioc a b, ∫ u in Set.Ioc a b,
        tri.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, u) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
    have hset : Set.Ioc a s = Set.Ioc a b ∩ Set.Iic s := by
      ext u; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · intro h; exact ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩
      · intro h; exact ⟨h.1.1, h.2⟩
    rw [hset, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    by_cases hus : u ≤ s <;> simp [tri, Set.indicator, hus]
  have hrhs : ∫ u in a..b, g u * ∫ s in u..b, f s =
      ∫ u in Set.Ioc a b, ∫ s in Set.Ioc a b,
        tri.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, u) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le hu.2, ← integral_const_mul]
    have hset : Set.Ioc u b = Set.Ioc a b ∩ Set.Ioi u := by
      ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · intro h; exact ⟨⟨hu.1.trans h.1, h.2⟩, h.1⟩
      · intro h; exact ⟨h.2, h.1.2⟩
    have hae : (Set.Ioc a b ∩ Set.Ioi u : Set ℝ) =ᵐ[volume] Set.Ioc a b ∩ Set.Ici u :=
      Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioi_ae_eq_Ici
    rw [hset, setIntegral_congr_set hae, ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hus : u ≤ s <;> simp [tri, Set.indicator, hus, mul_comm]
  rw [hlhs, hrhs]
  exact integral_integral_swap hind

/-- For any interval-integrable `β` on `a..b` (`a ≤ b`), the iterated primitive satisfies
`∫ s in a..b, β s * (∫ r in a..s, β r) ^ k / k! = (∫ r in a..b, β r) ^ (k + 1) / (k + 1)!`. -/
private lemma integral_mul_primitive_pow {a b : ℝ} (hab : a ≤ b) {β : ℝ → ℝ}
    (hβ : IntervalIntegrable β volume a b) (k : ℕ) :
    ∫ s in a..b, β s * (∫ r in a..s, β r) ^ k / (k.factorial : ℝ) =
      (∫ r in a..b, β r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k generalizing b with
  | zero =>
    simp
  | succ k ih =>
    have hB_cont : ContinuousOn (fun s ↦ ∫ r in a..s, β r) (Set.uIcc a b) :=
      continuousOn_primitive_uIcc hab hβ
    have hpow_int : ∀ m : ℕ, IntervalIntegrable
        (fun s ↦ β s * (∫ r in a..s, β r) ^ m / (m.factorial : ℝ)) volume a b := fun m ↦ by
      have h1 : IntervalIntegrable (fun s ↦ β s * (∫ r in a..s, β r) ^ m) volume a b :=
        hβ.mul_continuousOn (hB_cont.pow m)
      exact h1.div_const (m.factorial : ℝ)
    have hfub := fubini_triangle hab hβ (hpow_int k)
    have hlhs : ∫ s in a..b, β s * ∫ u in a..s,
          β u * (∫ r in a..u, β r) ^ k / (k.factorial : ℝ) =
        ∫ s in a..b, β s * (∫ r in a..s, β r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hab] at hs
      rw [ih hs.1 (hβ.mono_set (uIcc_sub_left hs))]
      ring
    have hrhs : ∫ u in a..b, (β u * (∫ r in a..u, β r) ^ k / (k.factorial : ℝ)) *
          ∫ s in u..b, β s =
        (∫ r in a..b, β r) *
          (∫ u in a..b, β u * (∫ r in a..u, β r) ^ k / (k.factorial : ℝ)) -
        ((k + 1 : ℕ) : ℝ) *
          ∫ u in a..b, β u * (∫ r in a..u, β r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hstep : ∀ u ∈ Set.uIcc a b,
          (β u * (∫ r in a..u, β r) ^ k / (k.factorial : ℝ)) * ∫ s in u..b, β s =
          (∫ r in a..b, β r) * (β u * (∫ r in a..u, β r) ^ k / (k.factorial : ℝ)) -
          ((k + 1 : ℕ) : ℝ) *
            (β u * (∫ r in a..u, β r) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hadj : (∫ r in a..u, β r) + (∫ s in u..b, β s) = ∫ r in a..b, β r :=
          intervalIntegral.integral_add_adjacent_intervals
            (hβ.mono_set (uIcc_sub_left hu))
            (hβ.mono_set (uIcc_sub_right hu))
        have hsub : ∫ s in u..b, β s = (∫ r in a..b, β r) - ∫ r in a..u, β r := by linarith
        rw [hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      rw [intervalIntegral.integral_congr hstep,
        intervalIntegral.integral_sub ((hpow_int k).const_mul _) ((hpow_int (k + 1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hlhs, hrhs, ih hab hβ] at hfub
    have hfac : ((k + 2).factorial : ℝ) = ((k + 1).factorial : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hsum : ((k + 2 : ℕ) : ℝ) *
        ∫ s in a..b, β s * (∫ r in a..s, β r) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        (∫ r in a..b, β r) ^ (k + 2) / ((k + 1).factorial : ℝ) := by
      have hcast : ((k + 2 : ℕ) : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, pow_succ', mul_div_assoc]
      linarith
    rw [hfac, ← div_div, eq_div_iff hk2, mul_comm]
    exact hsum

/-- Exponential primitive identity for any interval-integrable `β` on `a..b` (`a ≤ b`):
`∫ s in a..b, β s * exp (∫ r in a..s, β r) = exp (∫ r in a..b, β r) - 1`. -/
private lemma integral_mul_exp_primitive {a b : ℝ} (hab : a ≤ b) {β : ℝ → ℝ}
    (hβ : IntervalIntegrable β volume a b) :
    ∫ s in a..b, β s * Real.exp (∫ r in a..s, β r) = Real.exp (∫ r in a..b, β r) - 1 := by
  have hB_cont : ContinuousOn (fun s ↦ ∫ r in a..s, β r) (Set.Icc a b) := by
    rw [← Set.uIcc_of_le hab]
    exact continuousOn_primitive_uIcc hab hβ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  let F : ℕ → ℝ → ℝ := fun k s ↦ β s * (∫ r in a..s, β r) ^ k / (k.factorial : ℝ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioc a b)) := fun k ↦ by
    have h1 : IntervalIntegrable (F k) volume a b := by
      have hcont : ContinuousOn (fun s ↦ ∫ r in a..s, β r) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]; exact hB_cont
      exact (hβ.mul_continuousOn (hcont.pow k)).div_const _
    exact h1.1.aestronglyMeasurable
  have hF_bound : ∀ k, ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      ‖F k s‖ ≤ ‖β s‖ * (M ^ k / (k.factorial : ℝ)) := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
    have hBs : ‖∫ r in a..s, β r‖ ≤ M := hM s hs_icc
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hBs k) (Nat.cast_nonneg _))
      (norm_nonneg _)
  have hF_sum : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      HasSum (fun k ↦ F k s) (β s * Real.exp (∫ r in a..s, β r)) := by
    filter_upwards with s
    have hexp : HasSum (fun k : ℕ ↦ (∫ r in a..s, β r) ^ k / (k.factorial : ℝ))
        (Real.exp (∫ r in a..s, β r)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (∫ r in a..s, β r)
    simpa [F, mul_div_assoc] using hexp.mul_left (β s)
  have hdom_int : Integrable (fun s ↦ ‖β s‖ * Real.exp M) (volume.restrict (Set.Ioc a b)) :=
    hβ.1.norm.mul_const _
  have hdom_sum : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      HasSum (fun k ↦ ‖β s‖ * (M ^ k / (k.factorial : ℝ))) (‖β s‖ * Real.exp M) := by
    filter_upwards with s
    have hexp : HasSum (fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) (Real.exp M) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp M
    exact hexp.mul_left ‖β s‖
  have hhasSum : HasSum (fun k ↦ ∫ s in Set.Ioc a b, F k s)
      (∫ s in Set.Ioc a b, β s * Real.exp (∫ r in a..s, β r)) :=
    hasSum_integral_of_dominated_convergence (fun k s ↦ ‖β s‖ * (M ^ k / (k.factorial : ℝ)))
      hF_meas hF_bound (hdom_sum.mono fun _ h ↦ h.summable)
      (hdom_int.congr (hdom_sum.mono fun _ h ↦ h.tsum_eq.symm)) hF_sum
  have hterm : ∀ k, ∫ s in Set.Ioc a b, F k s =
      (∫ r in a..b, β r) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_mul_primitive_pow hab hβ k
  simp_rw [hterm] at hhasSum
  have hexp_b : HasSum (fun k : ℕ ↦ (∫ r in a..b, β r) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp (∫ r in a..b, β r) - 1) := by
    have h0 : HasSum (fun k : ℕ ↦ (∫ r in a..b, β r) ^ k / (k.factorial : ℝ))
        (Real.exp (∫ r in a..b, β r)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (∫ r in a..b, β r)
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [Finset.sum_range_one] using h1
  rw [intervalIntegral.integral_of_le hab]
  exact hhasSum.unique hexp_b

/-- Reverse exponential primitive identity:
`∫ s in a..b, β s * exp (∫ r in s..b, β r) = exp (∫ r in a..b, β r) - 1`. -/
private lemma integral_mul_exp_primitive_rev {a b : ℝ} (hab : a ≤ b) {β : ℝ → ℝ}
    (hβ : IntervalIntegrable β volume a b) :
    ∫ s in a..b, β s * Real.exp (∫ r in s..b, β r) = Real.exp (∫ r in a..b, β r) - 1 := by
  have hneg : ∫ s in a..b, (-β s) * Real.exp (∫ r in a..s, -β r) =
      Real.exp (∫ r in a..b, -β r) - 1 :=
    integral_mul_exp_primitive hab hβ.neg
  have hmul : Real.exp (∫ r in a..b, β r) *
      (∫ s in a..b, (-β s) * Real.exp (∫ r in a..s, -β r)) =
      Real.exp (∫ r in a..b, β r) * (Real.exp (∫ r in a..b, -β r) - 1) := by
    rw [hneg]
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hlhs : ∫ s in a..b, Real.exp (∫ r in a..b, β r) *
        ((-β s) * Real.exp (∫ r in a..s, -β r)) =
      -(∫ s in a..b, β s * Real.exp (∫ r in s..b, β r)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hadj : (∫ r in a..s, β r) + (∫ r in s..b, β r) = ∫ r in a..b, β r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hβ.mono_set (uIcc_sub_left hs))
        (hβ.mono_set (uIcc_sub_right hs))
    rw [intervalIntegral.integral_neg]
    have hexp : Real.exp (∫ r in a..b, β r) * Real.exp (-(∫ r in a..s, β r)) =
        Real.exp (∫ r in s..b, β r) := by
      rw [← Real.exp_add]
      congr 1; linarith
    calc Real.exp (∫ r in a..b, β r) * (-β s * Real.exp (-∫ r in a..s, β r))
        = -(β s * (Real.exp (∫ r in a..b, β r) * Real.exp (-∫ r in a..s, β r))) := by ring
      _ = -(β s * Real.exp (∫ r in s..b, β r)) := by rw [hexp]
  have hrhs : Real.exp (∫ r in a..b, β r) * (Real.exp (∫ r in a..b, -β r) - 1) =
      -(Real.exp (∫ r in a..b, β r) - 1) := by
    rw [intervalIntegral.integral_neg, mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
    ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- **Generalized Gronwall inequality.** Let `T ≥ 0` and let `ψ`, `α`, and `β` be
real-valued functions on `[0, T]`, with `β ≥ 0`. If
`ψ(t) ≤ α(t) + ∫₀ᵗ β(s) ψ(s) ds`, then
`ψ(t) ≤ α(t) + ∫₀ᵗ α(s) β(s) exp (∫ₛᵗ β(r) dr) ds` for every `t ∈ [0, T]`.
If moreover `α` is nondecreasing on `[0, T]`, then
`ψ(t) ≤ α(t) exp (∫₀ᵗ β(s) ds)` throughout that interval.

The functions are represented by maps `ℝ → ℝ` restricted to `Set.Icc 0 T`.
All integrals are oriented Lebesgue integrals. Finiteness is expressed by
interval integrability of `β` and `β * ψ` on `0..T` and of the weighted outer
integrand on `0..t` for every `t ∈ [0, T]`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§2.4, Lemma 2.7,
equations (2.34)–(2.36), p. 42; proof on p. 43 and Problem 2.11, p. 48)][teschl2012ode]. -/
theorem generalized_gronwall
    (T : ℝ) (hT : 0 ≤ T) (ψ α β : ℝ → ℝ)
    (hβ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ β t)
    (hβ_integrable : IntervalIntegrable β volume 0 T)
    (hβψ_integrable : IntervalIntegrable (fun s => β s * ψ s) volume 0 T)
    (hweighted_integrable : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable
        (fun s => α s * β s * Real.exp (∫ r in s..t, β r)) volume 0 t)
    (hψ : ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t + ∫ s in (0 : ℝ)..t, β s * ψ s) :
    (∀ t ∈ Set.Icc 0 T,
      ψ t ≤ α t + ∫ s in (0 : ℝ)..t,
        α s * β s * Real.exp (∫ r in s..t, β r)) ∧
    (MonotoneOn α (Set.Icc 0 T) →
      ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t * Real.exp (∫ s in (0 : ℝ)..t, β s)) := by
  let B : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, β r
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, β s * ψ s
  let g : ℝ → ℝ := fun s ↦ α s * β s * Real.exp (-B s)
  have hB_cont : ContinuousOn B (Set.uIcc 0 T) :=
    continuousOn_primitive_uIcc hT hβ_integrable
  have hU_cont : ContinuousOn U (Set.uIcc 0 T) :=
    continuousOn_primitive_uIcc hT hβψ_integrable
  have hB_adj : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∫ r in s..t, β r = B t - B s := by
    intro s hs t ht
    have h1 : B s + ∫ r in s..t, β r = B t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hβ_integrable.mono_set (uIcc_sub_left hs))
        (hβ_integrable.mono_set (by
          rw [Set.uIcc_of_le hT]
          exact Set.uIcc_subset_Icc hs ht))
    linarith
  -- `g` and `α * β` are interval-integrable on `0..T`
  have hg_int : IntervalIntegrable g volume 0 T := by
    have hT_int := hweighted_integrable T ⟨hT, le_rfl⟩
    have hconst : IntervalIntegrable
        (fun s ↦ Real.exp (-B T) * (α s * β s * Real.exp (∫ r in s..T, β r))) volume 0 T :=
      hT_int.const_mul (Real.exp (-B T))
    refine hconst.congr fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc 0 T := by
      rw [Set.uIoc_of_le hT] at hs; exact Set.Ioc_subset_Icc_self hs
    rw [hB_adj s hs_icc T ⟨hT, le_rfl⟩]
    dsimp only [g]
    have hexp : Real.exp (-B T) * Real.exp (B T - B s) = Real.exp (-B s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-B T) * (α s * β s * Real.exp (B T - B s))
        = α s * β s * (Real.exp (-B T) * Real.exp (B T - B s)) := by ring
      _ = α s * β s * Real.exp (-B s) := by rw [hexp]
  have hαβ_int : IntervalIntegrable (fun s ↦ α s * β s) volume 0 T := by
    have h1 : IntervalIntegrable (fun s ↦ g s * Real.exp (B s)) volume 0 T :=
      hg_int.mul_continuousOn (Real.continuous_exp.comp_continuousOn hB_cont)
    refine h1.congr fun s _ ↦ ?_
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- Define `W t = exp (B t) * ∫₀ᵗ g` and `V t = U t - W t`
  let W : ℝ → ℝ := fun t ↦ Real.exp (B t) * ∫ s in (0 : ℝ)..t, g s
  let V : ℝ → ℝ := fun t ↦ U t - W t
  have hW_eq : ∀ t ∈ Set.Icc 0 T,
      W t = ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r) := fun t ht ↦ by
    dsimp only [W]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hB_adj s hs_icc t ht]
    dsimp only [g]
    have hexp : Real.exp (B t) * Real.exp (-B s) = Real.exp (B t - B s) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc Real.exp (B t) * (α s * β s * Real.exp (-B s))
        = α s * β s * (Real.exp (B t) * Real.exp (-B s)) := by ring
      _ = α s * β s * Real.exp (B t - B s) := by rw [hexp]
  have hW_cont : ContinuousOn W (Set.uIcc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hB_cont).mul
      (continuousOn_primitive_uIcc hT hg_int)
  have hV_cont : ContinuousOn V (Set.uIcc 0 T) := hU_cont.sub hW_cont
  -- Fubini identity for `W`: `∫₀ᵗ β s * W s = W t - ∫₀ᵗ α s * β s`
  have hW_fub : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, β s * W s = W t - ∫ u in (0 : ℝ)..t, α u * β u := fun t ht ↦ by
    have hβt : IntervalIntegrable β volume 0 t :=
      hβ_integrable.mono_set (uIcc_sub_left ht)
    have hgt : IntervalIntegrable g volume 0 t :=
      hg_int.mono_set (uIcc_sub_left ht)
    have hβe : IntervalIntegrable (fun s ↦ β s * Real.exp (B s)) volume 0 t :=
      hβt.mul_continuousOn ((Real.continuous_exp.comp_continuousOn hB_cont).mono
        (uIcc_sub_left ht))
    have hfub := fubini_triangle ht.1 hβe hgt
    have hlhs : ∫ s in (0 : ℝ)..t, β s * W s =
        ∫ s in (0 : ℝ)..t, (β s * Real.exp (B s)) * ∫ u in (0 : ℝ)..s, g u := by
      refine intervalIntegral.integral_congr fun s _ ↦ by dsimp only [W]; ring
    rw [hlhs, hfub]
    have hrhs_in : ∀ u ∈ Set.uIcc 0 t,
        g u * ∫ s in u..t, β s * Real.exp (B s) =
          Real.exp (B t) * g u - α u * β u := by
      intro u hu
      rw [Set.uIcc_of_le ht.1] at hu
      have hβut : IntervalIntegrable β volume u t :=
        hβt.mono_set (uIcc_sub_right hu)
      have h1 : ∫ s in u..t, β s * Real.exp (B s) = Real.exp (B t) - Real.exp (B u) := by
        have hstep := integral_mul_exp_primitive hu.2 hβut
        have hmul : Real.exp (B u) * ∫ s in u..t, β s * Real.exp (∫ r in u..s, β r) =
            Real.exp (B u) * (Real.exp (∫ r in u..t, β r) - 1) := by rw [hstep]
        rw [← intervalIntegral.integral_const_mul] at hmul
        have hleft : ∫ s in u..t, Real.exp (B u) * (β s * Real.exp (∫ r in u..s, β r)) =
            ∫ s in u..t, β s * Real.exp (B s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hu.2] at hs
          have hs_icc : s ∈ Set.Icc 0 T := ⟨hu.1.trans hs.1, hs.2.trans ht.2⟩
          have hu_icc : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
          rw [hB_adj u hu_icc s hs_icc]
          have hexp : Real.exp (B u) * Real.exp (B s - B u) = Real.exp (B s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (B u) * (β s * Real.exp (B s - B u))
              = β s * (Real.exp (B u) * Real.exp (B s - B u)) := by ring
            _ = β s * Real.exp (B s) := by rw [hexp]
        have hright : Real.exp (B u) * (Real.exp (∫ r in u..t, β r) - 1) =
            Real.exp (B t) - Real.exp (B u) := by
          have hu_icc : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
          rw [hB_adj u hu_icc t ht, mul_sub, ← Real.exp_add, mul_one]
          congr 1; congr 1; ring
        rw [hleft, hright] at hmul
        exact hmul
      rw [h1]
      dsimp only [g]
      have hexp : Real.exp (-B u) * Real.exp (B u) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc α u * β u * Real.exp (-B u) * (Real.exp (B t) - Real.exp (B u))
          = Real.exp (B t) * (α u * β u * Real.exp (-B u)) -
            α u * β u * (Real.exp (-B u) * Real.exp (B u)) := by ring
        _ = Real.exp (B t) * (α u * β u * Real.exp (-B u)) - α u * β u := by rw [hexp, mul_one]
    rw [intervalIntegral.integral_congr hrhs_in,
      intervalIntegral.integral_sub (hgt.const_mul _)
        (hαβ_int.mono_set (uIcc_sub_left ht)),
      intervalIntegral.integral_const_mul]
  -- Integral inequality for `V`: `V t ≤ ∫₀ᵗ β s * V s`
  have hV_le : ∀ t ∈ Set.Icc 0 T, V t ≤ ∫ s in (0 : ℝ)..t, β s * V s := fun t ht ↦ by
    have hβt : IntervalIntegrable β volume 0 t :=
      hβ_integrable.mono_set (uIcc_sub_left ht)
    have hβψt : IntervalIntegrable (fun s ↦ β s * ψ s) volume 0 t :=
      hβψ_integrable.mono_set (uIcc_sub_left ht)
    have hαβt : IntervalIntegrable (fun s ↦ α s * β s) volume 0 t :=
      hαβ_int.mono_set (uIcc_sub_left ht)
    have hβUt : IntervalIntegrable (fun s ↦ β s * U s) volume 0 t :=
      hβt.mul_continuousOn (hU_cont.mono (uIcc_sub_left ht))
    have hβWt : IntervalIntegrable (fun s ↦ β s * W s) volume 0 t :=
      hβt.mul_continuousOn (hW_cont.mono (uIcc_sub_left ht))
    have hU_le : U t ≤ (∫ s in (0 : ℝ)..t, α s * β s) + ∫ s in (0 : ℝ)..t, β s * U s := by
      rw [← intervalIntegral.integral_add hαβt hβUt]
      refine intervalIntegral.integral_mono_on ht.1 hβψt (hαβt.add hβUt) fun s hs ↦ ?_
      have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 := hψ s hs_icc
      have h2 := hβ_nonneg s hs_icc
      nlinarith
    have hsub : ∫ s in (0 : ℝ)..t, β s * V s =
        (∫ s in (0 : ℝ)..t, β s * U s) - ∫ s in (0 : ℝ)..t, β s * W s := by
      rw [← intervalIntegral.integral_sub hβUt hβWt]
      refine intervalIntegral.integral_congr fun s _ ↦ by dsimp only [V]; ring
    rw [hsub, hW_fub t ht]
    dsimp only [V]
    linarith
  -- Iterate `V t ≤ ∫₀ᵗ β s * V s` to get `V t ≤ M * B(t)^k / k!`, hence `V t ≤ 0`
  have hV_nonpos : ∀ t ∈ Set.Icc 0 T, V t ≤ 0 := by
    have hV_cont_icc : ContinuousOn V (Set.Icc 0 T) := by
      rw [← Set.uIcc_of_le hT]; exact hV_cont
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont_icc
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT⟩)
    have hiter : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
        V t ≤ M * (B t ^ k / (k.factorial : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro t ht
        simpa using le_trans (le_abs_self (V t)) (hM t ht)
      | succ k ih =>
        intro t ht
        have hβt : IntervalIntegrable β volume 0 t :=
          hβ_integrable.mono_set (uIcc_sub_left ht)
        have hβVt : IntervalIntegrable (fun s ↦ β s * V s) volume 0 t :=
          hβt.mul_continuousOn (hV_cont.mono (uIcc_sub_left ht))
        have hpow_int : IntervalIntegrable
            (fun s ↦ M * (β s * B s ^ k / (k.factorial : ℝ))) volume 0 t :=
          ((hβt.mul_continuousOn ((hB_cont.mono (uIcc_sub_left ht)).pow k)).div_const
            (k.factorial : ℝ)).const_mul M
        have hstep : ∫ s in (0 : ℝ)..t, β s * V s ≤
            ∫ s in (0 : ℝ)..t, M * (β s * B s ^ k / (k.factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on ht.1 hβVt hpow_int fun s hs ↦ ?_
          have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have h1 := ih s hs_icc
          have h2 := hβ_nonneg s hs_icc
          have hmul := mul_le_mul_of_nonneg_left h1 h2
          linarith [show β s * (M * (B s ^ k / (k.factorial : ℝ))) =
            M * (β s * B s ^ k / (k.factorial : ℝ)) by ring]
        calc V t ≤ ∫ s in (0 : ℝ)..t, β s * V s := hV_le t ht
          _ ≤ ∫ s in (0 : ℝ)..t, M * (β s * B s ^ k / (k.factorial : ℝ)) := hstep
          _ = M * ∫ s in (0 : ℝ)..t, β s * B s ^ k / (k.factorial : ℝ) :=
              intervalIntegral.integral_const_mul _ _
          _ = M * (B t ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              rw [integral_mul_primitive_pow ht.1 hβt k]
    intro t ht
    have htend : Tendsto (fun k : ℕ ↦ M * (B t ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.summable_pow_div_factorial (B t)).tendsto_atTop_zero).const_mul M
    exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ht)
  have hpart1 : ∀ t ∈ Set.Icc 0 T,
      ψ t ≤ α t + ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r) := fun t ht ↦ by
    have h1 := hψ t ht
    have h2 := hV_nonpos t ht
    rw [← hW_eq t ht]
    dsimp only [V, U] at h2
    linarith
  refine ⟨hpart1, fun hα_mono t ht ↦ ?_⟩
  have hβt : IntervalIntegrable β volume 0 t :=
    hβ_integrable.mono_set (uIcc_sub_left ht)
  have hrev_int : IntervalIntegrable
      (fun s ↦ α t * (β s * Real.exp (∫ r in s..t, β r))) volume 0 t := by
    have h1 : IntervalIntegrable (fun s ↦ β s * Real.exp (B t - B s)) volume 0 t :=
      hβt.mul_continuousOn (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.sub (hB_cont.mono (uIcc_sub_left ht))))
    refine (h1.const_mul (α t)).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hs
    rw [hB_adj s ⟨hs.1.le, hs.2.trans ht.2⟩ t ht]
  have hle_int : ∫ s in (0 : ℝ)..t, α s * β s * Real.exp (∫ r in s..t, β r) ≤
      ∫ s in (0 : ℝ)..t, α t * (β s * Real.exp (∫ r in s..t, β r)) := by
    refine intervalIntegral.integral_mono_on ht.1 (hweighted_integrable t ht) hrev_int fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hα_le : α s ≤ α t := hα_mono hs_icc ht hs.2
    have hpos : 0 ≤ β s * Real.exp (∫ r in s..t, β r) :=
      mul_nonneg (hβ_nonneg s hs_icc) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hα_le hpos
    linarith [show α s * (β s * Real.exp (∫ r in s..t, β r)) =
      α s * β s * Real.exp (∫ r in s..t, β r) by ring]
  rw [intervalIntegral.integral_const_mul, integral_mul_exp_primitive_rev ht.1 hβt] at hle_int
  have h1 := hpart1 t ht
  linarith

end WantedExt.Analysis.GeneralizedGronwallWanted
