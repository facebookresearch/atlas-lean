/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast
public import Mathlib.Probability.Independence.ZeroOne

/-!
# Tests for the standardized paired contrast

Normalization and sign of the contrast on a concrete pair; the contrast at time $n + 1$ reads the
pair `ω n` and no other; the whole-pair filtration (both observations of the $(n+1)$-st pair are
measurable at time $n + 1$); the order of observations (for a positive variance the contrast at
time $n + 1$ is not measurable with respect to the first $n$ pairs); unit variance and the exact
conditional moment-generating function for a positive variance; and the main statements at
concrete parameters.

Every public declaration of `MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast`
has a direct test at concrete parameters: the difference laws (means $1$ and $3$, variance $2$;
common mean $3$, variance $2$), the probability-measure instance, the law of one pair, the two
equations and the measurability of the contrast, adaptedness, coordinate independence on the
i.i.d. path space of standard normal draws (a product formula for two concrete events), the
independence of the next contrast from the past pairs (a product formula), the conditional
sub-Gaussian bound from independence (for a standard normal coordinate), the standard normal law,
the conditional moment-generating function at $t = 1$, the sub-Gaussian bound at $t = 2$ (and at
$v = 0$, where the contrast is $0$), and the conditional sub-Gaussian bound with its almost sure
consequence at $t = 1$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Statistics.Sequential.PairedGaussianContrast

/-! ### Normalization, sign and observation order -/

/-- With variance $v = 2$, so that $\sqrt{2v} = 2$, a first pair with control observation $1$
and treatment observation $5$ gives $D_1 = (5 - 1)/2 = 2$: treatment minus control, divided by
$\sqrt{2v}$. -/
private theorem standardizedPairedContrast_two_one :
    standardizedPairedContrast 2 1 (fun _ ↦ ((1 : ℝ), (5 : ℝ))) = 2 := by
  have h : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
    rw [show 2 * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change ((5 : ℝ) - 1) / √(2 * ((2 : ℝ≥0) : ℝ)) = 2
  rw [h]
  norm_num

/-- The contrast at time $n + 1$ reads the pair `ω n` only: changing any other pair leaves it
unchanged. -/
example (v : ℝ≥0) (n k : ℕ) (hk : k ≠ n) (ω : ℕ → ℝ × ℝ) (w : ℝ × ℝ) :
    standardizedPairedContrast v (n + 1) (Function.update ω k w) =
      standardizedPairedContrast v (n + 1) ω := by
  simp [Function.update_of_ne hk.symm]

/-! ### The whole-pair filtration -/

/-- At time $n + 1$ the filtration of the pairs makes the whole pair `ω n` measurable. -/
private theorem measurable_pair_observationFiltration (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ ω n := by
  change Measurable[MeasurableSpace.pi.comap (range (n + 1)).restrict]
    fun ω : ℕ → ℝ × ℝ ↦ ω n
  exact (@measurable_pi_apply (range (n + 1)) (fun _ ↦ ℝ × ℝ) (fun _ ↦ inferInstance)
    ⟨n, mem_range.2 (Nat.lt_add_one n)⟩).comp (comap_measurable _)

/-- The control observation of the $(n+1)$-st pair is measurable at time $n + 1$. -/
example (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ (ω n).1 :=
  (measurable_pair_observationFiltration n).fst

/-- The treatment observation of the $(n+1)$-st pair is measurable at time $n + 1$. -/
example (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ (ω n).2 :=
  (measurable_pair_observationFiltration n).snd

/-- The contrast process is adapted to the filtration of the pairs. -/
example (v : ℝ≥0) :
    StronglyAdapted (observationFiltration (ℝ × ℝ)) (standardizedPairedContrast v) :=
  stronglyAdapted_standardizedPairedContrast v

/-- Observation order: for $v > 0$ the contrast $D_{n+1}$ is not measurable with respect to the
first $n$ pairs, so the conditional statement at time $n$ concerns a pair not yet observed. -/
private theorem not_measurable_standardizedPairedContrast (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (n : ℕ) :
    ¬ Measurable[observationFiltration (ℝ × ℝ) n] (standardizedPairedContrast v (n + 1)) := by
  intro h
  have hDm : Measurable (standardizedPairedContrast v (n + 1)) :=
    measurable_standardizedPairedContrast v (n + 1)
  have hX := hasLaw_standardizedPairedContrast μ hv n
  have hind := indep_standardizedPairedContrast_observationFiltration μ v n
  have hA : IndepSet (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0)
      (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0) (pairedGaussianNullLaw μ v) :=
    hind.indepSet_of_measurableSet ⟨Set.Iio 0, measurableSet_Iio, rfl⟩ (h measurableSet_Iio)
  have hlaw : ∀ s : Set ℝ, MeasurableSet s →
      pairedGaussianNullLaw μ v (standardizedPairedContrast v (n + 1) ⁻¹' s) =
        gaussianReal 0 1 s := fun s hs ↦ by
    rw [← hX.map_eq, Measure.map_apply hDm hs]
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rcases measure_eq_zero_or_one_of_indepSet_self hA with h0 | h1
  · rw [hlaw _ measurableSet_Iio] at h0
    have h0' := hac h0
    simp at h0'
  · have hc : pairedGaussianNullLaw μ v (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0)ᶜ =
        0 := (prob_compl_eq_zero_iff (hDm measurableSet_Iio)).2 h1
    rw [← Set.preimage_compl, Set.compl_Iio, hlaw _ measurableSet_Ici] at hc
    have hc' := hac (measure_mono_null Set.Ioi_subset_Ici_self hc)
    simp at hc'

/-! ### Positive variance: normalization and exactness -/

/-- For $v > 0$ the contrast has variance $1$. -/
example (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    Var[standardizedPairedContrast v (n + 1); pairedGaussianNullLaw μ v] = 1 := by
  calc Var[standardizedPairedContrast v (n + 1); pairedGaussianNullLaw μ v]
      = Var[id; (pairedGaussianNullLaw μ v).map (standardizedPairedContrast v (n + 1))] :=
        (variance_id_map (measurable_standardizedPairedContrast v (n + 1)).aemeasurable).symm
    _ = Var[id; gaussianReal 0 1] := by rw [(hasLaw_standardizedPairedContrast μ hv n).map_eq]
    _ = 1 := by rw [variance_id_gaussianReal, NNReal.coe_one]

/-- Exactness for $v > 0$: the conditional moment-generating function of $D_{n+1}$ given the
first $n$ pairs is $e^{t^2/2}$, the bound of variance proxy $1$. -/
example (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) (t : ℝ) :
    (pairedGaussianNullLaw μ v)[fun ω ↦ exp (t * standardizedPairedContrast v (n + 1) ω) |
        observationFiltration (ℝ × ℝ) n] =ᵐ[pairedGaussianNullLaw μ v]
      fun _ ↦ exp (t ^ 2 / 2) :=
  condExp_exp_mul_standardizedPairedContrast μ hv n t

/-! ### The main statements at concrete parameters -/

/-- Common mean $3$ and common variance $2$: the first contrast is standard normal. -/
example :
    HasLaw (standardizedPairedContrast 2 1) (gaussianReal 0 1) (pairedGaussianNullLaw 3 2) :=
  hasLaw_standardizedPairedContrast 3 two_ne_zero 0

/-- Common mean $3$ and common variance $2$: the first contrast is conditionally sub-Gaussian with
variance proxy $1$ given the trivial $\sigma$-algebra $\mathcal{F}_0$. -/
example :
    HasCondSubgaussianMGF (observationFiltration (ℝ × ℝ) 0)
      ((observationFiltration (ℝ × ℝ)).le 0) (standardizedPairedContrast 2 1) 1
      (pairedGaussianNullLaw 3 2) :=
  hasCondSubgaussianMGF_standardizedPairedContrast 3 2 0

/-! ### Direct tests at concrete parameters -/

/-- $\sqrt{2 \cdot 2} = 2$: the normalization constant for the variance $v = 2$. -/
private theorem sqrt_two_mul_two : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
  rw [show 2 * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `map_snd_sub_fst_gaussianReal_prod` with means $1$ and $3$ and variance $2$: the difference has
law $N(2, 4)$. -/
example : ((gaussianReal 1 2).prod (gaussianReal 3 2)).map (fun w : ℝ × ℝ ↦ w.2 - w.1) =
    gaussianReal 2 4 := by
  rw [map_snd_sub_fst_gaussianReal_prod]
  norm_num

/-- `map_snd_sub_fst_div_sqrt_gaussianReal_prod` with common mean $3$ and variance $2$:
$(Y - X)/2$ is standard normal. -/
example : ((gaussianReal 3 2).prod (gaussianReal 3 2)).map
    (fun w : ℝ × ℝ ↦ (w.2 - w.1) / 2) = gaussianReal 0 1 := by
  have h := map_snd_sub_fst_div_sqrt_gaussianReal_prod 3 (two_ne_zero : (2 : ℝ≥0) ≠ 0)
  rwa [sqrt_two_mul_two] at h

/-- `isProbabilityMeasure_pairedGaussianNullLaw`: the null law with mean $3$ and variance $2$ has
total mass $1$. -/
example : pairedGaussianNullLaw 3 2 Set.univ = 1 :=
  measure_univ

/-- `measurePreserving_eval_pairedGaussianNullLaw`: under the null law with mean $3$ and variance
$2$, the sixth pair has law $N(3, 2) \otimes N(3, 2)$. -/
example : (pairedGaussianNullLaw 3 2).map (fun ω : ℕ → ℝ × ℝ ↦ ω 5) =
    (gaussianReal 3 2).prod (gaussianReal 3 2) :=
  (measurePreserving_eval_pairedGaussianNullLaw 3 2 5).map_eq

/-- `standardizedPairedContrast_zero` on a concrete sequence of pairs. -/
example : standardizedPairedContrast 2 0 (fun _ ↦ ((1 : ℝ), (5 : ℝ))) = 0 :=
  standardizedPairedContrast_zero 2 _

/-- `standardizedPairedContrast_succ` with $v = 2$ on the pairs $w_{i+1} = (i, 2i)$: the fourth pair
$(3, 6)$ gives $D_4 = (6 - 3)/2 = 3/2$. -/
example : standardizedPairedContrast 2 (3 + 1) (fun i ↦ ((i : ℝ), 2 * (i : ℝ))) = 3 / 2 := by
  rw [standardizedPairedContrast_succ, sqrt_two_mul_two]
  norm_num

/-- `measurable_standardizedPairedContrast` for $v = 2$ at time $1$. -/
example : Measurable (standardizedPairedContrast 2 1) :=
  measurable_standardizedPairedContrast 2 1

/-- `indep_observationFiltration_comap_eval` on the i.i.d. path space of standard normal draws:
the events $\{x_1 \le 0\}$, which depends on the first draw, and $\{x_2 \le 0\}$ satisfy the product
formula. -/
example : (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) ({x | x 0 ≤ 0} ∩ {x | x 1 ≤ 0}) =
    (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) {x | x 0 ≤ 0} *
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) {x | x 1 ≤ 0} := by
  have h := indep_observationFiltration_comap_eval (gaussianReal 0 1) 1
  rw [Indep_iff] at h
  refine h _ _ ?_ ⟨Set.Iic 0, measurableSet_Iic, rfl⟩
  have hc : Measurable[observationFiltration ℝ 1] fun x : ℕ → ℝ ↦ x 0 := by
    change Measurable[MeasurableSpace.pi.comap (range 1).restrict] fun x : ℕ → ℝ ↦ x 0
    exact (@measurable_pi_apply (range 1) (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      ⟨0, mem_range.2 Nat.one_pos⟩).comp (comap_measurable _)
  exact hc measurableSet_Iic

/-- `indep_standardizedPairedContrast_observationFiltration` with mean $3$ and variance $2$: the
events $\{D_2 < 0\}$ and $\{x_1 \le 3\}$, on the control observation of the first pair, satisfy the
product formula. -/
example : pairedGaussianNullLaw 3 2
      ({ω | standardizedPairedContrast 2 2 ω < 0} ∩ {ω | (ω 0).1 ≤ 3}) =
    pairedGaussianNullLaw 3 2 {ω | standardizedPairedContrast 2 2 ω < 0} *
      pairedGaussianNullLaw 3 2 {ω | (ω 0).1 ≤ 3} := by
  have h := indep_standardizedPairedContrast_observationFiltration 3 2 1
  rw [Indep_iff] at h
  exact h _ _ ⟨Set.Iio 0, measurableSet_Iio, rfl⟩
    ((measurable_pair_observationFiltration 0).fst measurableSet_Iic)

/-- `HasSubgaussianMGF.hasCondSubgaussianMGF_of_indep` on the i.i.d. path space of standard normal
draws: the second draw is conditionally $1$-sub-Gaussian given the first. -/
example : HasCondSubgaussianMGF (observationFiltration ℝ 1) ((observationFiltration ℝ).le 1)
    (fun x : ℕ → ℝ ↦ x 1) 1 (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  have hX : HasLaw (fun x : ℕ → ℝ ↦ x 1) (gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) :=
    ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval_infinitePi _ 1).map_eq⟩
  have hSG : HasSubgaussianMGF (fun x : ℕ → ℝ ↦ x 1) 1
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← mgf_pos_iff, mgf_gaussianReal hX]
      exact exp_pos _
    · exact (mgf_gaussianReal hX t).trans_le (by simp)
  exact hSG.hasCondSubgaussianMGF_of_indep _ (measurable_pi_apply 1)
    (indep_observationFiltration_comap_eval (gaussianReal 0 1) 1).symm

/-- `condExp_exp_mul_standardizedPairedContrast` with mean $3$, variance $2$, $n = 0$ and $t = 1$:
$E[e^{D_1} \mid \mathcal{F}_0] = e^{1/2}$ almost surely. -/
example : (pairedGaussianNullLaw 3 2)[fun ω ↦ exp (1 * standardizedPairedContrast 2 1 ω) |
      observationFiltration (ℝ × ℝ) 0] =ᵐ[pairedGaussianNullLaw 3 2] fun _ ↦ exp (1 / 2) := by
  refine (condExp_exp_mul_standardizedPairedContrast 3 (two_ne_zero : (2 : ℝ≥0) ≠ 0) 0 1).trans ?_
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  norm_num

/-- `hasSubgaussianMGF_standardizedPairedContrast` with mean $3$, variance $2$ and $t = 2$:
$E[e^{2 D_1}] \le e^2$. -/
example : mgf (standardizedPairedContrast 2 1) (pairedGaussianNullLaw 3 2) 2 ≤ exp 2 := by
  refine ((hasSubgaussianMGF_standardizedPairedContrast 3 2 0).mgf_le 2).trans_eq ?_
  norm_num

/-- `hasSubgaussianMGF_standardizedPairedContrast` at $v = 0$, where the contrast is $0$. -/
example : HasSubgaussianMGF (standardizedPairedContrast 0 1) 1 (pairedGaussianNullLaw 3 0) ∧
    ∀ ω, standardizedPairedContrast 0 1 ω = 0 := by
  refine ⟨hasSubgaussianMGF_standardizedPairedContrast 3 0 0, fun ω ↦ ?_⟩
  change ((ω 0).2 - (ω 0).1) / √(2 * ((0 : ℝ≥0) : ℝ)) = 0
  simp

/-- `hasCondSubgaussianMGF_standardizedPairedContrast` with mean $3$, variance $2$, $n = 0$, and its
consequence at $t = 1$: $E[e^{D_1} \mid \mathcal{F}_0] \le e^{1/2}$ almost surely. -/
example : ∀ᵐ ω ∂(pairedGaussianNullLaw 3 2),
    (pairedGaussianNullLaw 3 2)[fun ω ↦ exp (1 * standardizedPairedContrast 2 1 ω) |
      observationFiltration (ℝ × ℝ) 0] ω ≤ exp (1 / 2) := by
  filter_upwards [(hasCondSubgaussianMGF_standardizedPairedContrast 3 2 0).ae_condExp_le 1]
    with ω h
  refine h.trans_eq ?_
  norm_num

end MathlibExtTest.Probability.Statistics.Sequential.PairedGaussianContrast
