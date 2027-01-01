/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InformationTheory.SteinTesting

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Achievable testing exponent.** For all sufficiently large sample sizes $n$, there is a
measurable randomized acceptance probability $T_n$ for the null law such that its mean under
$P^{\otimes n}$ exceeds $1-\epsilon$ and its mean under $Q^{\otimes n}$ is less than
$\exp(-nE)$. The test may depend on $n$; the two one-sample laws do not.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §14.5, Definition 14.13. -/
def Achievable (P Q : Measure Ω) (ε E : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ T : (Fin n → Ω) → ℝ, Measurable T ∧ (∀ x, T x ∈ Set.Icc 0 1) ∧
    1 - ε < ∫ x, T x ∂(Measure.pi fun _ : Fin n => P) ∧
    (∫ x, T x ∂(Measure.pi fun _ : Fin n => Q)) < Real.exp (-(n : ℝ) * E)

/-- **Optimal Stein testing exponent.** For iid observations, $V_\epsilon$ is the extended
nonnegative supremum of achievable miss-probability exponents at false-alarm tolerance
$\epsilon$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §14.5, Definition 14.13. -/
noncomputable def exponent (P Q : Measure Ω) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (E : ℝ) (_ : Achievable P Q ε E), ENNReal.ofReal E

/-- **Non-dominated case of Stein's lemma.** For probability measures $P,Q$ such that $P$ is not
absolutely continuous with respect to $Q$, the optimal iid exponent is infinite for every
positive false-alarm tolerance.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §14.5, proof of Theorem 14.14 (last paragraph). -/
theorem exponent_top_of_not_ac (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ¬ P ≪ Q) {ε : ℝ} (he : 0 < ε) : exponent P Q ε = ∞ := by
  classical
  obtain ⟨S, hm, hq, hp⟩ : ∃ S : Set Ω, MeasurableSet S ∧ Q S = 0 ∧ P S ≠ 0 := by
    by_contra! hg; apply h; apply Measure.AbsolutelyContinuous.mk
    intro s hs hz; exact hg s hs hz
  have pos : 0 < P.real S := measureReal_nonneg.lt_of_ne'
    (fun hz => hp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (measureReal_nonneg (μ := P) (s := Sᶜ))
    (show P.real Sᶜ < 1 by rw [measureReal_compl hm, probReal_univ]; linarith)
  have hpow (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
      (Measure.pi (fun _ : Fin n => μ)).real (Set.univ.pi (fun _ => Sᶜ)) = μ.real Sᶜ ^ n := by
    simp [Measure.real_def, Measure.pi_pi, ENNReal.toReal_pow]
  have hit (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
      (Measure.pi (fun _ : Fin n => μ)).real (Set.univ.pi (fun _ => Sᶜ))ᶜ = 1 - μ.real Sᶜ ^ n := by
    rw [measureReal_compl (MeasurableSet.pi (Set.to_countable _) fun _ _ => hm.compl),
      probReal_univ, hpow]
  have allRates (E : ℝ) : Achievable P Q ε E := by
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
    let A : Set (Fin n → Ω) := (Set.univ.pi (fun _ => Sᶜ))ᶜ
    have hA : MeasurableSet A := (MeasurableSet.pi (Set.to_countable _) fun _ _ => hm.compl).compl
    refine ⟨A.indicator 1, measurable_one.indicator hA, fun x => ?_, ?_, ?_⟩
    · by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    · rw [integral_indicator_one hA, hit]; linarith
    · rw [integral_indicator_one hA, hit, measureReal_compl hm, probReal_univ,
        (measureReal_eq_zero_iff (measure_ne_top _ _)).2 hq]
      simpa using Real.exp_pos (-(n : ℝ) * E)
  apply top_unique
  unfold exponent
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n => ?_
  rw [← ENNReal.ofReal_natCast]
  exact le_iSup₂_of_le (n : ℝ) (allRates n) le_rfl

end InformationTheory.SteinTesting
