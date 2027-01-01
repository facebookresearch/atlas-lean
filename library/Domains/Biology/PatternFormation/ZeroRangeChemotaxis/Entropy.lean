/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Dynamics
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.SiteLaw

import Mathlib.Tactic

/-!
# Entropy inequalities for the zero-range process

A regularised relative entropy with respect to the grand-canonical measure, its comparison with the
Kullback-Leibler divergence, and the entropy inequality on a finite set of configurations.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal

variable {d N : ℕ} {g : ℕ → ℝ} {gs g0 : ℝ}

/-- Weight `∏_x ψ_x ^ η_x / (g(η_x)! Z(ψ_x))` of a configuration in the grand-canonical measure,
where `ψ_x = φ / p_x`. -/
noncomputable def gcWeight (g : ℕ → ℝ) (p : Site d N → ℝ) (φ : ℝ) (η : Config d N) : ℝ :=
  ∏ x, siteWt g ((p x)⁻¹ * φ) (η x) / partFun g ((p x)⁻¹ * φ)

/-- The function `(1 + t) log (1 + t)`. -/
noncomputable def entDensity (t : ℝ) : ℝ := (1 + t) * Real.log (1 + t)

/-- Regularised relative entropy on a finite set `S` of the weights `m` with respect to the weights
`ν`: the sum of `ν η * h (m η / ν η)` over `S`, where `h t = (1 + t) log (1 + t)`. -/
noncomputable def ent (ν m : Config d N → ℝ) (S : Finset (Config d N)) : ℝ :=
  ∑ η ∈ S, ν η * entDensity (m η / ν η)

section Scalar

private theorem entDensity_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ entDensity t :=
  mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

private theorem entDensity_le_klFun {t : ℝ} (ht : 0 ≤ t) : entDensity t ≤ klFun t + 2 * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [entDensity, klFun]
  · have h1 : t * (Real.log (1 + t) - Real.log t) ≤ 1 := by
      rw [← Real.log_div (by positivity) ht.ne']
      have h2 : Real.log ((1 + t) / t) ≤ (1 + t) / t - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      calc t * Real.log ((1 + t) / t) ≤ t * ((1 + t) / t - 1) := by gcongr
        _ = 1 := by field_simp; ring
    have h3 : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
      linarith
    simp only [entDensity, klFun]
    nlinarith

private theorem mul_le_entDensity_add_exp {f : ℝ} (hf : 0 ≤ f) (u : ℝ) : f * u ≤
    entDensity f + Real.exp u := by
  rcases le_or_gt (-(1 + f)) u with hu | hu
  · have h1 : (1 + f) * (1 + (u - Real.log (1 + f))) ≤ Real.exp u := by
      have h2 := Real.add_one_le_exp (u - Real.log (1 + f))
      rw [Real.exp_sub, Real.exp_log (by linarith)] at h2
      rw [add_comm (1 : ℝ) (u - _), ← le_div_iff₀' (by linarith)]
      exact h2
    simp only [entDensity]
    nlinarith
  · have h1 : f * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf (by linarith)
    linarith [entDensity_nonneg hf, Real.exp_pos u]

/-- The derivative of `entDensity` at `t ≥ 0` is `log (1 + t) + 1`. -/
theorem hasDerivAt_entDensity {t : ℝ} (ht : 0 ≤ t) : HasDerivAt entDensity
    (Real.log (1 + t) + 1) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : (1 + t) ≠ 0 := by linarith
  refine (h1.fun_mul (h1.log h2)).congr_deriv ?_
  field_simp

/-- For `a, b, c ≥ 0`, a lower bound of the entropy production of one bond, with a parameter `l`. -/
theorem two_mul_abs_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (l : ℝ) :
    2 * l * |c * a - c * b| - l ^ 2 * (c * a + c * b + 2 * c) ≤
      (c * a - c * b) * (Real.log (1 + a) - Real.log (1 + b)) := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → b ≤ a →
      2 * l * |a - b| - l ^ 2 * (a + b + 2) ≤ (a - b) * (Real.log (1 + a) - Real.log (1 + b)) := by
    intro a b ha hb hab
    have hA : 0 < 1 + a := by linarith
    have hB : 0 < 1 + b := by linarith
    have h1 : (a - b) / (1 + a) ≤ Real.log (1 + a) - Real.log (1 + b) := by
      have h2 := Real.log_le_sub_one_of_pos (div_pos hB hA)
      rw [Real.log_div hB.ne' hA.ne'] at h2
      have h3 : (1 + b) / (1 + a) - 1 = -((a - b) / (1 + a)) := by field_simp; ring
      linarith
    have h4 : (a - b) * ((a - b) / (1 + a)) ≤
        (a - b) * (Real.log (1 + a) - Real.log (1 + b)) :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    refine le_trans ?_ h4
    rw [abs_of_nonneg (sub_nonneg.2 hab), ← mul_div_assoc, le_div_iff₀ hA]
    nlinarith [sq_nonneg ((a - b) - l * (1 + a)), mul_nonneg (sq_nonneg l) hB.le,
      mul_nonneg (mul_nonneg (sq_nonneg l) hB.le) hA.le]
  have key2 : 2 * l * |a - b| - l ^ 2 * (a + b + 2) ≤
      (a - b) * (Real.log (1 + a) - Real.log (1 + b)) := by
    rcases le_total b a with h | h
    · exact key ha hb h
    · have := key hb ha h
      rw [abs_sub_comm] at this
      linarith
  have h5 := mul_le_mul_of_nonneg_left key2 hc
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  linarith

end Scalar

section Weights

variable {p : Site d N → ℝ} {φ : ℝ}

/-- Under `IsRate`, `gcWeight` is positive for a positive environment and a positive fugacity. -/
theorem gcWeight_pos (hg : IsRate g gs g0) (hp : ∀ x, 0 < p x) (hφ : 0 < φ) (η : Config d N) :
    0 < gcWeight g p φ η :=
  Finset.prod_pos fun x _ => div_pos (siteWt_pos hg (mul_pos (inv_pos.2 (hp x)) hφ) _)
    (partFun_pos hg (mul_pos (inv_pos.2 (hp x)) hφ).le)

/-- Detailed balance for a particle added at `x`, under `IsRate` and for a positive environment. -/
theorem gcWeight_add_single (hg : IsRate g gs g0) (hp : ∀ x, 0 < p x) (φ : ℝ) (ξ : Config d N)
    (x : Site d N) :
    p x * g (ξ x + 1) * gcWeight g p φ (ξ + Pi.single x 1) = φ * gcWeight g p φ ξ := by
  classical
  unfold gcWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun x => siteWt g ((p x)⁻¹ * φ) (ξ x) / partFun g ((p x)⁻¹ * φ))
      (Finset.mem_univ x)]
  have h1 : ∏ z ∈ Finset.univ.erase x, siteWt g ((p z)⁻¹ * φ) ((ξ + Pi.single x 1 : Config d N) z) /
      partFun g ((p z)⁻¹ * φ) =
      ∏ z ∈ Finset.univ.erase x, siteWt g ((p z)⁻¹ * φ) (ξ z) / partFun g ((p z)⁻¹ * φ) :=
    Finset.prod_congr rfl fun z hz => by
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hz)]
  rw [h1]
  have h2 := siteWt_succ hg ((p x)⁻¹ * φ) (ξ x)
  have h3 : (ξ + Pi.single x 1 : Config d N) x = ξ x + 1 := by simp
  rw [h3]
  have h4 := (hp x).ne'
  set P := ∏ z ∈ Finset.univ.erase x, siteWt g ((p z)⁻¹ * φ) (ξ z) / partFun g ((p z)⁻¹ * φ)
  calc p x * g (ξ x + 1) * (siteWt g ((p x)⁻¹ * φ) (ξ x + 1) / partFun g ((p x)⁻¹ * φ) * P)
      = p x * (g (ξ x + 1) * siteWt g ((p x)⁻¹ * φ) (ξ x + 1)) / partFun g ((p x)⁻¹ * φ) *
        P := by ring
    _ = φ * (siteWt g ((p x)⁻¹ * φ) (ξ x) / partFun g ((p x)⁻¹ * φ) * P) := by
        rw [h2]; field_simp

/-- Under `IsRate`, for `p, φ > 0`, `h ≥ 0`, one-site sums bound sector sums of `gcWeight * ∏ h`. -/
theorem sum_sector_gcWeight_mul_prod_le (hg : IsRate g gs g0) (hp : ∀ x, 0 < p x) (hφ : 0 < φ)
    (Q : ℕ) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) :
    ∑ η ∈ sector d N Q, gcWeight g p φ η * ∏ x, h (η x) ≤
      ∏ x, ∑ n ∈ Finset.range (Q + 1),
        siteWt g ((p x)⁻¹ * φ) n / partFun g ((p x)⁻¹ * φ) * h n := by
  classical
  rw [Finset.prod_univ_sum]
  have h0 : ∀ (x : Site d N) (n : ℕ), 0 ≤ siteWt g ((p x)⁻¹ * φ) n / partFun g ((p x)⁻¹ * φ) :=
    fun x n => div_nonneg (siteWt_nonneg hg (mul_pos (inv_pos.2 (hp x)) hφ).le _)
      (partFun_pos hg (mul_pos (inv_pos.2 (hp x)) hφ).le).le
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun η _ => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun η _ _ => Finset.prod_nonneg fun x _ => mul_nonneg (h0 x _) (hh _))
  rw [gcWeight, ← Finset.prod_mul_distrib]

/-- Under `IsRate` and for `p, φ > 0`, the weights `gcWeight` of a sector add up to at most `1`. -/
theorem sum_sector_gcWeight_le_one (hg : IsRate g gs g0) (hp : ∀ x, 0 < p x) (hφ : 0 < φ) (Q : ℕ) :
    ∑ η ∈ sector d N Q, gcWeight g p φ η ≤ 1 := by
  have h1 := sum_sector_gcWeight_mul_prod_le (d := d) hg hp hφ Q (fun _ => 1) fun _ => zero_le_one
  simp only [Finset.prod_const_one, mul_one] at h1
  refine h1.trans (Finset.prod_le_one₀ (fun x _ => Finset.sum_nonneg fun n _ => ?_) fun x _ => ?_)
  · exact div_nonneg (siteWt_nonneg hg (mul_pos (inv_pos.2 (hp x)) hφ).le _)
      (partFun_pos hg (mul_pos (inv_pos.2 (hp x)) hφ).le).le
  · have h2 := (mul_pos (inv_pos.2 (hp x)) hφ).le
    rw [← Finset.sum_div, div_le_one (partFun_pos hg h2)]
    exact partTrunc_le_partFun hg h2 Q

/-- Under `IsRate`, the one-site law at a fugacity `ψ ≥ 0` is a probability measure. -/
theorem isProbabilityMeasure_siteLaw (hg : IsRate g gs g0) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    IsProbabilityMeasure (siteLaw g ψ) := by
  constructor
  rw [siteLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have h1 : ∀ n, 0 ≤ ψ ^ n / rateFact g n / partFun g ψ := fun n =>
    div_nonneg (siteWt_nonneg hg hψ n) (partFun_pos hg hψ).le
  rw [← ENNReal.ofReal_tsum_of_nonneg h1 ((summable_siteWt hg hψ).div_const _), tsum_div_const,
    ← partFun, div_self (partFun_pos hg hψ).ne', ENNReal.ofReal_one]

/-- Under `IsRate` and for `p, φ > 0`, the grand-canonical mass of `η` is `gcWeight g p φ η`. -/
theorem mass_grandCan (hg : IsRate g gs g0) (hp : ∀ x, 0 < p x) (hφ : 0 < φ) (η : Config d N) :
    mass (grandCan g p φ) η = gcWeight g p φ η := by
  have h1 : ∀ x, IsProbabilityMeasure (siteLaw g ((p x)⁻¹ * φ)) := fun x =>
    isProbabilityMeasure_siteLaw hg (mul_pos (inv_pos.2 (hp x)) hφ).le
  rw [mass, measureReal_def, grandCan, Measure.pi_singleton, ENNReal.toReal_prod, gcWeight]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [siteLaw, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one, ENNReal.toReal_ofReal]
  · rfl
  · exact div_nonneg (siteWt_nonneg hg (mul_pos (inv_pos.2 (hp x)) hφ).le _)
      (partFun_pos hg (mul_pos (inv_pos.2 (hp x)) hφ).le).le

/-- If `mass ν > 0`, a relative entropy `≤ C`, with `C ≥ 0`, gives `ent ≤ C + 2` on finite sets. -/
theorem ent_le_of_klDiv_le {μ ν : Measure (Config d N)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : ∀ η, 0 < mass ν η) {C : ℝ} (hC : 0 ≤ C)
    (h : klDiv μ ν ≤ ENNReal.ofReal C) (S : Finset (Config d N)) :
    ent (mass ν) (mass μ) S ≤ C + 2 := by
  have hac : μ ≪ ν := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).1
  have hrn : ∀ η, (μ.rnDeriv ν η).toReal = mass μ η / mass ν η := by
    intro η
    have h1 := Measure.setLIntegral_rnDeriv hac {η}
    rw [lintegral_singleton] at h1
    rw [mass, mass, measureReal_def, measureReal_def, ← h1, ENNReal.toReal_mul, mul_div_assoc,
      div_self, mul_one]
    exact (hν η).ne'
  have hf : ∀ η, 0 ≤ mass μ η / mass ν η := fun η => div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
  have h2 : ∑ η ∈ S, mass ν η * klFun (mass μ η / mass ν η) ≤ C := by
    rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_sum_of_nonneg fun η _ =>
      mul_nonneg (mass_nonneg _ _) (klFun_nonneg (hf η))]
    refine le_trans ?_ h
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (S : Set (Config d N)) _)
    rw [lintegral_finset]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [hrn, mul_comm, ENNReal.ofReal_mul (klFun_nonneg (hf η))]
    congr 1
    exact ofReal_measureReal
  have h3 : ∑ η ∈ S, mass μ η ≤ 1 := by
    simp only [mass]
    rw [sum_measureReal_singleton]
    exact measureReal_le_one
  calc ent (mass ν) (mass μ) S
      ≤ ∑ η ∈ S, (mass ν η * klFun (mass μ η / mass ν η) + 2 * mass μ η) := by
        refine Finset.sum_le_sum fun η _ => ?_
        have h4 := mul_le_mul_of_nonneg_left (entDensity_le_klFun (hf η)) (hν η).le
        have h5 : mass ν η * (2 * (mass μ η / mass ν η)) = 2 * mass μ η := by
          have := (hν η).ne'
          field_simp
        rw [mul_add, h5] at h4
        exact h4
    _ ≤ C + 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith

/-- The regularised entropy of nonnegative weights is nonnegative. -/
theorem ent_nonneg {ν m : Config d N → ℝ} (hν : ∀ η, 0 ≤ ν η) (hm : ∀ η, 0 ≤ m η)
    (S : Finset (Config d N)) : 0 ≤ ent ν m S :=
  Finset.sum_nonneg fun η _ => mul_nonneg (hν η) (entDensity_nonneg (div_nonneg (hm η) (hν η)))

/-- Entropy inequality on a finite set, for `ν > 0` and weights `m ≥ 0` of total at most `1`. -/
theorem sum_mul_le_ent {ν m : Config d N → ℝ} (hν : ∀ η, 0 < ν η) (hm : ∀ η, 0 ≤ m η)
    {S : Finset (Config d N)} (hm1 : ∑ η ∈ S, m η ≤ 1) (U : Config d N → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hU : ∑ η ∈ S, ν η * Real.exp (U η) ≤ Real.exp c) :
    ∑ η ∈ S, m η * U η ≤ ent ν m S + 1 + c := by
  have h1 : ∀ η ∈ S, m η * U η ≤ ν η * entDensity (m η / ν η) +
      Real.exp (-c) * (ν η * Real.exp (U η)) + c * m η := by
    intro η _
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_entDensity_add_exp (div_nonneg (hm η) (hν η).le) (U η - c)) (hν η).le
    have h3 : ν η * (m η / ν η * (U η - c)) = m η * (U η - c) := by
      have := (hν η).ne'
      field_simp
    rw [h3, mul_add, sub_eq_add_neg, Real.exp_add] at h2
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 : Real.exp (-c) * ∑ η ∈ S, ν η * Real.exp (U η) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; simp
  have h5 : c * ∑ η ∈ S, m η ≤ c := mul_le_of_le_one_right hc hm1
  simp only [ent]
  linarith

end Weights

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
