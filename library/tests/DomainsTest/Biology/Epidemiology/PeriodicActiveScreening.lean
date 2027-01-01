/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PeriodicActiveScreening
public import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for periodic active screening

The hypotheses of the eradication threshold hold for an explicit prevalence, for all parameters and
every positive initial prevalence. With growth rate and screening interval `1`, a round that
removes two thirds of the infected drives the average prevalence to zero, for a prevalence that
starts at the carrying capacity.
-/

@[expose] public noncomputable section

open Real Filter Set Topology MathlibExt.Biology.Dynamics.Logistic
open Domains.Biology.Epidemiology.PeriodicActiveScreening

namespace DomainsTest.Biology.Epidemiology.PeriodicActiveScreening

/-- The prevalence just after round `n`, when a round multiplies the prevalence by `q`. -/
def afterRound (κ K τ q x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => q * logistic κ K (afterRound κ K τ q x₀ n) τ

/-- The prevalence at time `t`, when a round multiplies the prevalence by `q`. -/
def prevalence (κ K τ q x₀ t : ℝ) : ℝ :=
  logistic κ K (afterRound κ K τ q x₀ ⌊t / τ⌋₊) (t - ⌊t / τ⌋₊ * τ)

variable {κ K τ q x₀ : ℝ}

theorem afterRound_pos (hκ : 0 < κ) (hK : 0 < K) (hτ : 0 < τ) (hq : 0 < q) (hx₀ : 0 < x₀) (n : ℕ) :
    0 < afterRound κ K τ q x₀ n := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    have hden := logistic_denom_pos (r := κ) (t := τ) hK ih (Or.inl (mul_pos hκ hτ).le)
    rw [afterRound, logistic]
    positivity

theorem prevalence_eq (hτ : 0 < τ) {n : ℕ} {t : ℝ} (ht : t ∈ Ico (n * τ) ((n + 1) * τ)) :
    prevalence κ K τ q x₀ t = logistic κ K (afterRound κ K τ q x₀ n) (t - n * τ) := by
  have h0 : 0 ≤ t / τ := div_nonneg ((by positivity : 0 ≤ n * τ).trans ht.1) hτ.le
  have : ⌊t / τ⌋₊ = n := (Nat.floor_eq_iff h0).2 ⟨(le_div_iff₀ hτ).2 ht.1, (div_lt_iff₀ hτ).2 ht.2⟩
  rw [prevalence, this]

theorem hasDerivAt_shifted (hκ : 0 < κ) (hK : 0 < K) (hτ : 0 < τ) (hq : 0 < q) (hx₀ : 0 < x₀)
    (n : ℕ) {t : ℝ} (ht : n * τ ≤ t) :
    HasDerivAt (fun u => logistic κ K (afterRound κ K τ q x₀ n) (u - n * τ))
      (κ * logistic κ K (afterRound κ K τ q x₀ n) (t - n * τ) *
        (1 - logistic κ K (afterRound κ K τ q x₀ n) (t - n * τ) / K)) t :=
  (hasDerivAt_logistic hK.ne' (logistic_denom_pos hK (afterRound_pos hκ hK hτ hq hx₀ n)
    (Or.inl (mul_nonneg hκ.le (sub_nonneg.2 ht)))).ne').comp_sub_const t (n * τ)

-- The hypotheses on the prevalence hold for all positive `κ`, `K`, `τ`, `q` and `x₀`.
theorem prevalence_spec (hκ : 0 < κ) (hK : 0 < K) (hτ : 0 < τ) (hq : 0 < q) (hx₀ : 0 < x₀) :
    let f := prevalence κ K τ q x₀
    0 < f 0 ∧
      (∀ n : ℕ, ∀ t ∈ Ioo (n * τ) ((n + 1) * τ), HasDerivAt f (κ * f t * (1 - f t / K)) t) ∧
      (∀ n : ℕ, ContinuousWithinAt f (Ici (n * τ)) (n * τ)) ∧
      ∀ n : ℕ, Tendsto (fun t => q * f t) (𝓝[<] ((n + 1) * τ)) (𝓝 (f ((n + 1) * τ))) := by
  have hlt (n : ℕ) : n * τ < (n + 1) * τ := by linarith
  have hround (n : ℕ) : prevalence κ K τ q x₀ (n * τ) = afterRound κ K τ q x₀ n := by
    rw [prevalence_eq hτ ⟨le_rfl, hlt n⟩, sub_self, logistic_zero _ hK.ne']
  have hd := fun n {t} => hasDerivAt_shifted hκ hK hτ hq hx₀ n (t := t)
  refine ⟨?_, fun n t ht => ?_, fun n => ?_, fun n => ?_⟩
  · have h := hround 0
    rw [Nat.cast_zero, zero_mul] at h
    exact h ▸ hx₀
  · rw [prevalence_eq hτ (Ioo_subset_Ico_self ht)]
    refine (hd n ht.1.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      using prevalence_eq hτ (Ioo_subset_Ico_self hu)
  · refine ((hd n le_rfl).continuousAt.continuousWithinAt).congr_of_eventuallyEq
      ?_ (prevalence_eq hτ ⟨le_rfl, hlt n⟩)
    filter_upwards [Ico_mem_nhdsGE (hlt n)] with u hu using prevalence_eq hτ hu
  · have h := (hd n (hlt n).le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio ((n + 1) * τ)))
    have he : prevalence κ K τ q x₀ ((n + 1) * τ) =
        q * logistic κ K (afterRound κ K τ q x₀ n) ((n + 1) * τ - n * τ) := by
      have := hround (n + 1)
      push_cast at this
      rw [this, afterRound, show (n + 1) * τ - n * τ = τ by ring]
    rw [he]
    refine (h.const_mul _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (hlt n)] with u hu
    rw [prevalence_eq hτ (Ioo_subset_Ico_self hu)]

-- With `κ = K = τ = p = 1` and `s = 2 / 3`, the interval `1` is below the threshold `log 3`.
example : Tendsto (fun n : ℕ => ∫ t in (n : ℝ)..(n + 1), prevalence 1 1 1 (1 - 1 * (2 / 3)) 1 t)
    atTop (𝓝 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := prevalence_spec (κ := 1) (K := 1) (τ := 1) (q := 1 - 1 * (2 / 3))
    (x₀ := 1) one_pos one_pos one_pos (by norm_num) one_pos
  have h := (tendsto_average_prevalence_zero one_pos one_pos one_pos one_pos (by norm_num)
    (by norm_num) h0 h1 h2 h3).2.2 (by
      have : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 exp_one_lt_three.le
      rw [show (1 : ℝ) - 1 * (2 / 3) = 3⁻¹ by norm_num, log_inv, neg_neg, div_one]
      exact this)
  simpa using h

end DomainsTest.Biology.Epidemiology.PeriodicActiveScreening
