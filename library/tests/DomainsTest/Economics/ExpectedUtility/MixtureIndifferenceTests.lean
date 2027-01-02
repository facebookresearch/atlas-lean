/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.ExpectedUtility.MixtureIndifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for objectives that are indifferent to mixtures

* A Lipschitz objective that is not indifferent to mixtures: `K(μ) = -|∫ x dμ - 1/2|` gives the
  same value `-1/2` to the point masses at `0` and `1`, but `0` to their even mixture.
* The independence axiom of expected utility, strict part included, holds for every continuous
  objective that is indifferent to mixtures on a compact metric space: by
  `exists_increasing_comp_expected_utility` it ranks laws like an expected utility, which is
  affine in the mixture weights.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Economics.ExpectedUtility
open scoped ENNReal BoundedContinuousFunction
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein
  enorm_integral_sub_le_mul_wasserstein_one)

namespace DomainsTest.Economics.ExpectedUtility.MixtureIndifference

/-! ### A Lipschitz objective that is not indifferent to mixtures -/

-- Integrals against a law with two atoms.
theorem integral_two_atoms {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y z : Y) (h : Y → ℝ) :
    ∫ x, h x ∂(ENNReal.ofReal s • Measure.dirac y + ENNReal.ofReal (1 - s) • Measure.dirac z) =
      s * h y + (1 - s) * h z := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hs0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- The even law on the two values of `Bool`. -/
private noncomputable def half : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 - 1 / 2) • Measure.dirac false

private instance half_isProbabilityMeasure : IsProbabilityMeasure half := ⟨by
  simp only [half, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

-- The mean of the even mixture of two laws with finite means.
private theorem integral_comp_half (σ : Kernel Bool ℝ) [IsMarkovKernel σ]
    (ht : Integrable id (σ true)) (hf : Integrable id (σ false)) :
    ∫ x, x ∂(σ ∘ₘ half) = 1 / 2 * ∫ x, x ∂σ true + (1 - 1 / 2) * ∫ x, x ∂σ false := by
  have hint : Integrable id (σ ∘ₘ half) := by
    rw [Measure.integrable_comp_iff aestronglyMeasurable_id]
    exact ⟨ae_of_all _ fun i => by cases i <;> assumption, Integrable.of_finite⟩
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢
  have h := Kernel.integral_comp hint
  simp only [Kernel.const_apply, id] at h
  rw [h]
  exact integral_two_atoms (by norm_num) (by norm_num) true false _

/-- **Lipschitz is not enough.** The objective `K(μ) = -|∫ x dμ - 1/2|`, which is Lipschitz for
the Wasserstein distance of order `1`, violates indifference to mixtures: the point masses at `0`
and `1` have the same value `-1/2`, yet the even mixture of the two has value `0`, more than the
value `-1/2` of the even mixture of the point mass at `0` with itself. -/
example : ¬ ∀ (ρ : Measure Bool) [IsProbabilityMeasure ρ] (κ κ' : Kernel Bool ℝ)
    [IsMarkovKernel κ] [IsMarkovKernel κ'],
    (∀ i, -|∫ x, x ∂(κ' i) - 1 / 2| ≤ -|∫ x, x ∂(κ i) - 1 / 2|) →
      -|∫ x, x ∂(κ' ∘ₘ ρ) - 1 / 2| ≤ -|∫ x, x ∂(κ ∘ₘ ρ) - 1 / 2| := by
  intro h
  let κ : Kernel Bool ℝ := Kernel.const Bool (Measure.dirac 0)
  let κ' : Kernel Bool ℝ := Kernel.ofFunOfCountable fun i =>
    if i then Measure.dirac 1 else Measure.dirac 0
  have hκ' : IsMarkovKernel κ' := ⟨fun i => by
    cases i
    · change IsProbabilityMeasure (Measure.dirac (0 : ℝ)); infer_instance
    · change IsProbabilityMeasure (Measure.dirac (1 : ℝ)); infer_instance⟩
  have hd : ∀ a : ℝ, Integrable id (Measure.dirac a) := fun a => integrable_dirac (by simp)
  have hκ0 : ∀ i, κ i = Measure.dirac 0 := fun i => rfl
  have hκ't : κ' true = Measure.dirac 1 := rfl
  have hκ'f : κ' false = Measure.dirac 0 := rfl
  have hle := h half κ κ' fun i => by
    cases i
    · rw [hκ'f, hκ0]
    · rw [hκ't, hκ0, integral_dirac, integral_dirac]
      norm_num
  rw [integral_comp_half κ (by rw [hκ0]; exact hd 0) (by rw [hκ0]; exact hd 0),
    integral_comp_half κ' (by rw [hκ't]; exact hd 1) (by rw [hκ'f]; exact hd 0),
    hκ0, hκ0, hκ't, hκ'f, integral_dirac, integral_dirac] at hle
  norm_num at hle

/-- **The objective is Lipschitz.** For laws with finite first moment,
`|K μ - K ν| ≤ W₁(μ, ν)` for `K(μ) = -|∫ x dμ - 1/2|`. -/
example (μ ν : ProbabilityMeasure ℝ) (hμ : Integrable id (μ : Measure ℝ))
    (hν : Integrable id (ν : Measure ℝ)) :
    ENNReal.ofReal (abs (-abs (∫ x, x ∂(μ : Measure ℝ) - 1 / 2) -
      -abs (∫ x, x ∂(ν : Measure ℝ) - 1 / 2))) ≤ wasserstein 1 μ ν := by
  have hw := enorm_integral_sub_le_mul_wasserstein_one (f := id) (L := 1) LipschitzWith.id hμ hν
  simp only [id, ENNReal.coe_one, one_mul] at hw
  refine le_trans ?_ hw
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_sub_neg]
  calc abs (abs (∫ x, x ∂(ν : Measure ℝ) - 1 / 2) - abs (∫ x, x ∂(μ : Measure ℝ) - 1 / 2))
      ≤ abs ((∫ x, x ∂(ν : Measure ℝ) - 1 / 2) - (∫ x, x ∂(μ : Measure ℝ) - 1 / 2)) :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = abs (∫ x, x ∂(μ : Measure ℝ) - ∫ x, x ∂(ν : Measure ℝ)) := by
        rw [abs_sub_comm]
        congr 1
        ring

/-! ### Independence, strict part included -/

/-- **Strict independence.** For a continuous objective `K` that is indifferent to mixtures on
a compact metric space, `K ν < K μ` implies that mixing `μ` with any law `r` gives a strictly
larger value than mixing `ν` with `r`, with the same positive weight. -/
example {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] (K : ProbabilityMeasure X → ℝ) (hK : Continuous K)
    (hmix : ∀ {I : Type} [MeasurableSpace I] (ρ : Measure I) [IsProbabilityMeasure ρ]
      (κ κ' : Kernel I X) [IsMarkovKernel κ] [IsMarkovKernel κ'],
      (∀ i, K ⟨κ' i, inferInstance⟩ ≤ K ⟨κ i, inferInstance⟩) →
        K ⟨κ' ∘ₘ ρ, inferInstance⟩ ≤ K ⟨κ ∘ₘ ρ, inferInstance⟩)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (μ ν r m m' : ProbabilityMeasure X)
    (hm : (m : Measure X) = ENNReal.ofReal s • (μ : Measure X) +
      ENNReal.ofReal (1 - s) • (r : Measure X))
    (hm' : (m' : Measure X) = ENNReal.ofReal s • (ν : Measure X) +
      ENNReal.ofReal (1 - s) • (r : Measure X))
    (hlt : K ν < K μ) : K m' < K m := by
  obtain ⟨f, φ, hf, -, -, hiff⟩ := exists_increasing_comp_expected_utility K hK hmix
  have hint : ∀ σ : ProbabilityMeasure X, Integrable f (σ : Measure X) := fun σ =>
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _
  -- the expected utility is affine in the mixture weights
  have hU : ∀ σ τ : Measure X, Integrable f σ → Integrable f τ →
      ∫ x, f x ∂(ENNReal.ofReal s • σ + ENNReal.ofReal (1 - s) • τ) =
        s * ∫ x, f x ∂σ + (1 - s) * ∫ x, f x ∂τ := fun σ τ hσ hτ => by
    rw [integral_add_measure (hσ.smul_measure (by simp)) (hτ.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hs0.le,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  have hlt' : ∫ x, f x ∂(ν : Measure X) < ∫ x, f x ∂(μ : Measure X) :=
    lt_of_not_ge fun hge => absurd ((hiff ν μ).2 hge) (not_le.2 hlt)
  refine lt_of_not_ge fun hge => ?_
  have h := (hiff m' m).1 hge
  rw [hm, hm', hU _ _ (hint μ) (hint r), hU _ _ (hint ν) (hint r)] at h
  nlinarith

end DomainsTest.Economics.ExpectedUtility.MixtureIndifference
