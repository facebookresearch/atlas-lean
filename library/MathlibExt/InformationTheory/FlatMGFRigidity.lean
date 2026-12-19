/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Basic

namespace InformationTheory

open ProbabilityTheory MeasureTheory Real Set

private lemma opposite_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hp : mgf X P t = 1) (hm : mgf X P (-t) = 1) : X =ᵐ[P] 0 := by
  let U := fun x => exp (t*X x)
  let V := fun x => exp (-t*X x)
  have ui : Integrable U P := integrable_of_integral_eq_one hp
  have vi : Integrable V P := integrable_of_integral_eq_one hm
  have prod (x) : U x*V x = 1 := by dsimp [U,V]; rw [← exp_add]; ring_nf; simp
  have eq (x) : U x*(U x+V x-2) = (U x-1)^2 := by nlinarith [prod x]
  have nz (x) : 0 < U x := exp_pos _
  have nonneg (x) : 0 ≤ U x+V x-2 :=
    nonneg_of_mul_nonneg_right ((eq x).symm ▸ sq_nonneg _) (nz x)
  have zero : ∫ x, (U x+V x-2) ∂P = 0 := by
    have hUV : Integrable (fun x => U x + V x) P := ui.add vi
    rw [integral_sub hUV (integrable_const _), integral_add ui vi, integral_const]
    change mgf X P t + mgf X P (-t) - _ = 0; norm_num [hp,hm]
  have ae := (integral_eq_zero_iff_of_nonneg nonneg ((ui.add vi).sub (integrable_const _))).mp zero
  filter_upwards [ae] with x hx
  change U x+V x-2 = 0 at hx
  have e := eq x; rw [hx,mul_zero] at e
  have one : U x = 1 := by nlinarith
  have hz : t * X x = 0 := Real.exp_injective (by simpa only [exp_zero] using one)
  exact (mul_eq_zero.mp hz).resolve_left ht

/-- **A flat moment-generating function detects the zero law.** A real random variable is zero
almost surely exactly when its exponential moments are one throughout some interval around
zero. In fact it suffices to check one pair of opposite nonzero arguments.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Lemma 15.4, p. 296, for the implication from a neighborhood of zero.
The two-argument criterion is a strengthening.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem flat_mgf_rigidity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) :
    ((∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Set.Ioo (-ε) ε, mgf X P u = 1) ↔ X =ᵐ[P] 0) ∧
    (∀ t : ℝ, t ≠ 0 → ((mgf X P t = 1 ∧ mgf X P (-t) = 1) ↔ X =ᵐ[P] 0)) := by
  have unit (h : X =ᵐ[P] 0) (t : ℝ) : mgf X P t = 1 := by
    rw [mgf_congr h, mgf_zero_fun, probReal_univ]
  constructor
  · refine ⟨?_, fun h => ⟨1,zero_lt_one,fun t _ => unit h t⟩⟩
    rintro ⟨ε,he,h⟩
    exact opposite_moments P X (t := ε/2) (by positivity) (h _ ⟨by linarith,by linarith⟩)
      (h _ ⟨by linarith,by linarith⟩)
  · intro t ht; exact ⟨fun h => opposite_moments P X ht h.1 h.2, fun h => ⟨unit h _,unit h _⟩⟩

end InformationTheory
