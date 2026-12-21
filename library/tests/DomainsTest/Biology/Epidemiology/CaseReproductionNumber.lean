/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CaseReproductionNumber
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Tests for case and instantaneous reproduction numbers

Continuous instance: exponential incidence `I t = e^t`, generation-time density `w τ = e^{-τ}` and
separable kernel `β t τ = 2 e^{-τ}`. It solves the renewal equation, total infectivity is `e^t / 2`,
and every conjunct of the continuous half gives `R = R_c = 2`, the Euler–Lotka reproduction number
`1 + r T` of an exponential generation interval with mean `T = 1` at growth rate `r = 1`.
A generic corollary: constant instantaneous reproduction makes case reproduction the same constant.

Binned instance: incidence `I t = 2^t` on integer bins, masses `w 1 = w 2 = 1/2` and kernel
`β t j = (8/3) w j`. It solves the binned renewal equation, the binned total infectivity is
`(3/8) 2^t`, and the three binned conjuncts give `R = R_c = 8/3`.
-/

open MeasureTheory Set Real

namespace DomainsTest.Biology.Epidemiology.CaseReproductionNumber

open WantedExt.Biology.Epidemiology

/-! ## Continuous instance -/

private lemma integral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    ∫ τ in Ici (0 : ℝ), exp (-a * τ) = 1 / a := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero,
    neg_div_neg_eq]

private lemma integrableOn_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ => exp (-a * τ)) (Ici (0 : ℝ)) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (exp_neg_integrableOn_Ioi 0 ha)

private lemma integrableOn_exp_neg_Ici : IntegrableOn (fun τ => exp (-τ)) (Ici (0 : ℝ)) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (integrableOn_exp_neg_Ioi 0)

private lemma integral_exp_neg_Ici : ∫ τ in Ici (0 : ℝ), exp (-τ) = 1 := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]

private lemma exp_sub_mul_exp_neg (t τ : ℝ) :
    exp (t - τ) * exp (-τ) = exp t * exp (-2 * τ) := by
  rw [← exp_add, ← exp_add]
  ring_nf

/-- The kernel `β t τ = 2 e^{-τ}` of the continuous instance. -/
local notation "βc" => fun (_ : ℝ) (τ : ℝ) => 2 * Real.exp (-τ)

/-- The continuous half of the theorem, instantiated at `I t = e^t`, `w τ = e^{-τ}`, `Φ = 2`. -/
private lemma continuous_instance :
    (∀ t τ, 0 ≤ τ → 2 * exp (-τ) = instantaneousReproduction βc t * exp (-τ)) ∧
    (∀ t, 0 < totalInfectivity (fun t => exp t) (fun τ => exp (-τ)) t →
      instantaneousReproduction βc t =
        exp t / totalInfectivity (fun t => exp t) (fun τ => exp (-τ)) t) ∧
    (∀ t, caseReproduction βc t =
      ∫ τ in Ici (0 : ℝ), instantaneousReproduction βc (t + τ) * exp (-τ)) ∧
    (∀ (r : ℝ), 0 < exp 0 → (∀ t, exp t = exp 0 * exp (r * t)) →
      IntegrableOn (fun τ => exp (-r * τ) * exp (-τ)) (Ici (0 : ℝ)) →
      ∀ t,
        instantaneousReproduction βc t = caseReproduction βc t ∧
        caseReproduction βc t = 1 / (∫ τ in Ici (0 : ℝ), exp (-r * τ) * exp (-τ)) ∧
        caseReproduction βc t =
          MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
            (generationIntervalMeasure fun τ => exp (-τ)) r) :=
  caseReproduction_eq_forwardAverage.1 (fun t => exp t) (fun _ => 2) (fun τ => exp (-τ))
    βc (fun _ => (exp_pos _).le) (fun _ _ _ => by positivity)
    (fun _ _ => (exp_pos _).le) integrableOn_exp_neg_Ici integral_exp_neg_Ici
    (fun _ _ _ => rfl)
    (fun t => by
      simp only [exp_sub_mul_exp_neg]
      exact Integrable.const_mul (integrableOn_exp_neg_mul_Ici two_pos) _)
    (fun _ => Integrable.const_mul integrableOn_exp_neg_Ici 2)
    (fun t => by
      have h : ∀ τ, 2 * exp (-τ) * exp (t - τ) = 2 * exp t * exp (-2 * τ) := fun τ => by
        rw [mul_assoc, mul_comm (exp (-τ)), exp_sub_mul_exp_neg]
        ring
      simp only [h]
      rw [integral_const_mul, integral_exp_neg_mul_Ici two_pos]
      ring)

private lemma totalInfectivity_instance (t : ℝ) :
    totalInfectivity (fun t => exp t) (fun τ => exp (-τ)) t = exp t / 2 := by
  rw [totalInfectivity]
  simp only [exp_sub_mul_exp_neg]
  rw [integral_const_mul, integral_exp_neg_mul_Ici two_pos]
  ring

/-- First conjunct: the kernel factors as instantaneous reproduction times `w`. -/
example (t τ : ℝ) (hτ : 0 ≤ τ) :
    2 * exp (-τ) = instantaneousReproduction βc t * exp (-τ) :=
  continuous_instance.1 t τ hτ

/-- Second conjunct: instantaneous reproduction is incidence over total infectivity, here `2`. -/
example (t : ℝ) : instantaneousReproduction βc t = 2 := by
  have hT : 0 < totalInfectivity (fun t => exp t) (fun τ => exp (-τ)) t := by
    rw [totalInfectivity_instance]
    positivity
  rw [continuous_instance.2.1 t hT, totalInfectivity_instance]
  field_simp

/-- Third conjunct: case reproduction is the forward `w`-weighted average. -/
example (t : ℝ) : caseReproduction βc t =
    ∫ τ in Ici (0 : ℝ),
      instantaneousReproduction βc (t + τ) * exp (-τ) :=
  continuous_instance.2.2.1 t

/-- Fourth conjunct at growth rate `r = 1`: both reproduction numbers equal `2`, the reciprocal of
the exponential moment and the Euler–Lotka reproduction number of the generation interval. -/
example (t : ℝ) :
    instantaneousReproduction βc t =
        caseReproduction βc t ∧
      caseReproduction βc t = 2 ∧
      MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
        (generationIntervalMeasure fun τ => exp (-τ)) 1 = 2 := by
  have hmom : ∀ τ : ℝ, exp (-1 * τ) * exp (-τ) = exp (-2 * τ) := fun τ => by
    rw [← exp_add]
    ring_nf
  obtain ⟨h1, h2, h3⟩ := continuous_instance.2.2.2 1 (exp_pos 0)
    (fun t => by rw [exp_zero, one_mul, one_mul])
    (by simpa only [hmom] using integrableOn_exp_neg_mul_Ici two_pos) t
  simp only [hmom, integral_exp_neg_mul_Ici two_pos] at h2
  norm_num at h2
  exact ⟨h1, h2, h3 ▸ h2⟩

/-- Generic corollary of the third conjunct: if instantaneous reproduction is constantly `c`,
then so is case reproduction. -/
example (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (c : ℝ)
    (hI : ∀ t, 0 ≤ I t) (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ) (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
    (hw_integrable : IntegrableOn w (Ici (0 : ℝ))) (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
    (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
    (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
    (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
    (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ))
    (hconst : ∀ t, instantaneousReproduction β t = c) (t : ℝ) :
    caseReproduction β t = c := by
  rw [(caseReproduction_eq_forwardAverage.1 I Φ w β hI hβ hw hw_integrable hw_mass hseparable
    hpast hforward hrenewal).2.2.1 t]
  simp only [hconst]
  rw [integral_const_mul, hw_mass, mul_one]

/-! ## Binned instance -/

/-- Generation-time masses `1/2` at lags `1` and `2`. -/
private noncomputable def w₂ : ℕ → ℝ
  | 1 => 1 / 2
  | 2 => 1 / 2
  | _ => 0

private lemma w₂_succ_of_two_le {j : ℕ} (hj : 2 ≤ j) : w₂ (j + 1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2 + k + 1 = k + 3 by omega]
  rfl

private lemma tsum_eq_two {f : ℕ → ℝ} (hf : ∀ j, 2 ≤ j → f j = 0) :
    ∑' j, f j = f 0 + f 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) (fun b hb => hf b (by simp at hb; omega))]
  simp [Finset.sum_range_succ]

private lemma summable_two {f : ℕ → ℝ} (hf : ∀ j, 2 ≤ j → f j = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.range 2) (fun b hb => hf b (by simp at hb; omega))

private lemma two_zpow_sub_one (t : ℤ) : (2 : ℝ) ^ (t - 1) = 2 ^ t / 2 := by
  rw [zpow_sub₀ two_ne_zero, zpow_one]

private lemma two_zpow_sub_two (t : ℤ) : (2 : ℝ) ^ (t - 2) = 2 ^ t / 4 := by
  rw [zpow_sub₀ two_ne_zero]
  norm_num

private lemma binnedTotalInfectivity_instance (t : ℤ) :
    binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ t = 3 / 8 * 2 ^ t := by
  rw [binnedTotalInfectivity,
    tsum_eq_two (fun j hj => by rw [w₂_succ_of_two_le hj, mul_zero])]
  norm_num [w₂, two_zpow_sub_one, two_zpow_sub_two]
  ring

/-- The kernel `β t j = (8/3) w j` of the binned instance. -/
local notation "βb" => fun (_ : ℤ) (j : ℕ) => (8 / 3 : ℝ) * w₂ j

/-- The binned half of the theorem, instantiated at `I t = 2^t`, `w 1 = w 2 = 1/2`, `Φ = 8/3`. -/
private lemma binned_instance :
    (∀ t, 0 < binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ t →
      binnedInstantaneousReproduction βb t =
        2 ^ t / binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ t) ∧
    (∀ t, binnedCaseReproduction βb t =
      ∑' j : ℕ, w₂ (j + 1) * binnedInstantaneousReproduction βb (t + (j + 1 : ℕ))) ∧
    (∀ t, (∀ j : ℕ, 0 < binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ (t + (j + 1 : ℕ))) →
      binnedCaseReproduction βb t =
        ∑' j : ℕ, w₂ (j + 1) * (2 : ℝ) ^ (t + (j + 1 : ℕ)) /
          binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ (t + (j + 1 : ℕ))) :=
  caseReproduction_eq_forwardAverage.2 (fun t => (2 : ℝ) ^ t) (fun _ => 8 / 3) w₂
    βb (fun _ => by positivity)
    (fun _ j _ => by
      unfold w₂
      split <;> norm_num)
    (fun j _ => by
      unfold w₂
      split <;> norm_num)
    (summable_two fun _ hj => w₂_succ_of_two_le hj)
    (by
      rw [tsum_eq_two fun _ hj => w₂_succ_of_two_le hj]
      norm_num [w₂])
    (fun _ _ _ => rfl)
    (fun _ => summable_two fun _ hj => by rw [w₂_succ_of_two_le hj, mul_zero])
    (fun _ => summable_two fun _ hj => by rw [w₂_succ_of_two_le hj, mul_zero])
    (fun t => by
      rw [tsum_eq_two (fun j hj => by rw [w₂_succ_of_two_le hj, mul_zero, zero_mul])]
      norm_num [w₂, two_zpow_sub_one, two_zpow_sub_two]
      ring)

private lemma binnedTotalInfectivity_instance_pos (t : ℤ) :
    0 < binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ t := by
  rw [binnedTotalInfectivity_instance]
  positivity

private lemma binnedInstantaneous_instance (t : ℤ) :
    binnedInstantaneousReproduction βb t = 8 / 3 := by
  rw [binned_instance.1 t (binnedTotalInfectivity_instance_pos t),
    binnedTotalInfectivity_instance]
  field_simp

/-- First binned conjunct: instantaneous reproduction is incidence over total infectivity. -/
example (t : ℤ) : binnedInstantaneousReproduction βb t =
    (2 : ℝ) ^ t / (3 / 8 * 2 ^ t) := by
  rw [binned_instance.1 t (binnedTotalInfectivity_instance_pos t),
    binnedTotalInfectivity_instance]

/-- Second binned conjunct: case reproduction is the forward weighted sum, here `8/3`. -/
example (t : ℤ) : binnedCaseReproduction βb t = 8 / 3 := by
  rw [binned_instance.2.1 t]
  simp only [binnedInstantaneous_instance]
  rw [tsum_mul_right, tsum_eq_two fun _ hj => w₂_succ_of_two_le hj]
  norm_num [w₂]

/-- Third binned conjunct: case reproduction as the sum of weighted incidence quotients. -/
example (t : ℤ) : binnedCaseReproduction βb t =
    ∑' j : ℕ, w₂ (j + 1) * (2 : ℝ) ^ (t + (j + 1 : ℕ)) /
      binnedTotalInfectivity (fun t => (2 : ℝ) ^ t) w₂ (t + (j + 1 : ℕ)) :=
  binned_instance.2.2 t fun _ => binnedTotalInfectivity_instance_pos _

end DomainsTest.Biology.Epidemiology.CaseReproductionNumber
