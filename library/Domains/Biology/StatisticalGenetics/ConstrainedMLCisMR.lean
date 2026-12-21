/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.InformationTheory.VectorGaussianKL

/-! # Selection of pleiotropic variants by constrained Gaussian likelihood

The profile is an infimum: an exact-support model with unrestricted slope need not be closed.
In the five-variant example its closure contains the true mean even under a smaller support size.
Uniform separation of the smaller and equal-size wrong supports suffices for BIC consistency.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Set
open scoped BigOperators Topology

namespace StatisticalGenetics.CisMR

local notation "E" m:arg => EuclideanSpace ℝ (Fin m)
local notation "M" m:arg => Matrix (Fin m) (Fin m) ℝ

/-- A conditional cis-MR parameter consists of a real causal slope, a vector of `m` exposure
coefficients, and a vector of `m` direct outcome coefficients.
Sources: Lin and Pan (2024), doi:10.1038/s41467-024-50385-y, Eqs. (4), (11). -/
structure Parameter (m : ℕ) where
  /-- The causal slope of the exposure in the outcome equation.
Sources: Lin and Pan (2024), Eq. (4). -/
  slope : ℝ
  /-- The joint exposure effects of the `m` variants.
Sources: Lin and Pan (2024), Eq. (4). -/
  exposure : Fin m → ℝ
  /-- The direct, nonmediated outcome effects of the `m` variants.
Sources: Lin and Pan (2024), Eq. (4). -/
  direct : Fin m → ℝ

variable {m : ℕ}

/-- The conditional outcome coefficients are `θ b + r` for slope `θ`, exposure effects `b` and
pleiotropic effects `r`.
Sources: Lin and Pan (2024), Eq. (4). -/
def Parameter.outcome (p : Parameter m) (i : Fin m) : ℝ := p.slope * p.exposure i + p.direct i

/-- The invalid set for selection comprises exactly the indices with nonzero direct effect.
Sources: Lin and Pan (2024), Eq. (13) and Assumption 1. -/
def Parameter.invalid (p : Parameter m) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ p.direct i ≠ 0

/-- The population mean pair is the joint exposure vector and the joint outcome vector.
Sources: Lin and Pan (2024), Eq. (11). -/
def Parameter.means (p : Parameter m) : E m × E m := (toLp 2 p.exposure, toLp 2 p.outcome)

/-- Given parameter `p` and covariance matrices `S,T`, the sampling law is the product of the
exposure and outcome Gaussian laws with these means and covariances. The interpretation as the
specified covariances requires positive semidefiniteness.
Sources: Lin and Pan (2024), Eq. (11) and the two-sample independence preceding Eq. (12). -/
abbrev sampleLaw (p : Parameter m) (S T : M m) :=
  (multivariateGaussian p.means.1 S).prod (multivariateGaussian p.means.2 T)

/-- For known positive definite covariance matrices `S,T`, the deviance up to constants is the
sum of the two inverse-covariance quadratic losses of observations `z` from the means of `p`.
The matrix inverse uses Lean's total convention outside the nonsingular case.
Sources: Lin and Pan (2024), Eq. (12), multiplied by `-2`. -/
def deviance (S T : M m) (z : E m × E m) (p : Parameter m) : ℝ :=
  (ofLp z.1 - p.exposure) ⬝ᵥ S⁻¹ *ᵥ (ofLp z.1 - p.exposure) +
    (ofLp z.2 - p.outcome) ⬝ᵥ T⁻¹ *ᵥ (ofLp z.2 - p.outcome)

/-- Given sample size `n`, complexity `k`, known covariances, observations, and a nonempty set
of fitted parameters `F`, BIC is the infimum deviance on `F` plus `k log n`. The infimum agrees
with a fitted minimum when attained; the definition is total also on the empty set.
Sources: Lin and Pan (2024), Eqs. (13)–(14); the infimum convention is used here. -/
def bic (n k : ℕ) (S T : M m) (z : E m × E m) (F : Set (Parameter m)) : ℝ :=
  (⨅ p : F, deviance S T z p.val) + (k : ℝ) * Real.log n

private lemma dev_nonneg {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (z) (p : Parameter m) :
    0 ≤ deviance S T z p := by
  unfold deviance
  apply add_nonneg
  · simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (ofLp z.1 - p.exposure)
  · simpa using hT.inv.posSemidef.dotProduct_mulVec_nonneg (ofLp z.2 - p.outcome)

/-- For positive definite known covariances, any feasible class `F`, sample size and penalty
count, its profiled BIC is Borel measurable in the pair of observed summaries, even when the
infimum is not attained.
Sources: Derived here for the profile in Lin and Pan (2024), Eqs. (12)–(14). -/
theorem measurable_bic {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (n k : ℕ)
    (F : Set (Parameter m)) : Measurable (fun z ↦ bic n k S T z F) := by
  unfold bic
  refine (upperSemicontinuous_ciInf (f := fun (q : F) (z : E m × E m) ↦ deviance S T z q.val)
    (fun z ↦ ⟨0, Set.forall_mem_range.mpr fun q ↦ dev_nonneg hS hT z q.val⟩) ?_).measurable.add
      measurable_const
  intro q
  apply Continuous.upperSemicontinuous
  unfold deviance
  simp only [dotProduct, mulVec, Pi.sub_apply]
  fun_prop

private lemma bic_le {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (n k : ℕ) (z)
    {F : Set (Parameter m)} {p : Parameter m} (hp : p ∈ F) :
    bic n k S T z F ≤ deviance S T z p + k * Real.log n := by
  unfold bic
  refine add_le_add_left (ciInf_le (f := fun q : F ↦ deviance S T z q.val) ?_ ⟨p, hp⟩) _
  exact ⟨0, Set.forall_mem_range.mpr fun q ↦ dev_nonneg hS hT z q.1⟩

private lemma le_bic {S T : M m} {n k : ℕ} {z} {F : Set (Parameter m)} (hne : F.Nonempty)
    {c : ℝ} (hc : ∀ p ∈ F, c ≤ deviance S T z p) :
    c + k * Real.log n ≤ bic n k S T z F := by
  let _ : Nonempty F := hne.to_subtype
  unfold bic
  exact add_le_add_left (le_ciInf fun q : F ↦ hc q.1 q.2) _

/-- For positive definite covariances and any feasible parameter `p` minimizing deviance over
its feasible class `F`, at sample size `n` and penalty count `k` the infimum-based BIC equals
the usual fitted deviance at `p` plus `k log n`.
Sources: Lin and Pan (2024), Eqs. (13)–(14); agreement at an attained fit derived here. -/
theorem bic_eq_of_minimizer {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (n k : ℕ) (z)
    {F : Set (Parameter m)} {p : Parameter m} (hp : p ∈ F)
    (hmin : ∀ q ∈ F, deviance S T z p ≤ deviance S T z q) :
    bic n k S T z F = deviance S T z p + k * Real.log n :=
  le_antisymm (bic_le hS hT n k z hp) (le_bic ⟨p, hp⟩ hmin)

open MathlibExt.InformationTheory.VectorGaussianKL
  (integrable_quadratic_multivariateGaussian integral_quadratic_multivariateGaussian)

private lemma dev_integrable (p q : Parameter m) {S T : M m} (hS : S.PosDef) (hT : T.PosDef) :
    Integrable (fun z ↦ deviance S T z q) (sampleLaw p S T) := by
  have hx := integrable_quadratic_multivariateGaussian p.means.1 q.means.1 S S⁻¹ hS.posSemidef
  have hy := integrable_quadratic_multivariateGaussian p.means.2 q.means.2 T T⁻¹ hT.posSemidef
  simpa only [deviance, sampleLaw, Parameter.means, ofLp_sub, Pi.add_def] using
    (hx.comp_fst _).add (hy.comp_snd _)

/-- For any true and fitted `m`-variant parameters `p,q` and positive definite covariances `S,T`,
the expected deviance at `q` is `2m` plus its deviance evaluated at the true mean pair.
Sources: Derived here from Lin and Pan (2024), Eqs. (11)–(12). -/
theorem expected_deviance (p q : Parameter m) {S T : M m} (hS : S.PosDef) (hT : T.PosDef) :
    (∫ z, deviance S T z q ∂sampleLaw p S T) = 2 * (m : ℝ) + deviance S T p.means q := by
  let f := fun x : E m ↦ ofLp (x - q.means.1) ⬝ᵥ S⁻¹ *ᵥ ofLp (x - q.means.1)
  let g := fun y : E m ↦ ofLp (y - q.means.2) ⬝ᵥ T⁻¹ *ᵥ ofLp (y - q.means.2)
  have hdev (z : E m × E m) : deviance S T z q = f z.1 + g z.2 := by
    simp only [deviance, f, g, Parameter.means, ofLp_sub]
  simp_rw [hdev]
  have hx := integrable_quadratic_multivariateGaussian p.means.1 q.means.1 S S⁻¹ hS.posSemidef
  have hy := integrable_quadratic_multivariateGaussian p.means.2 q.means.2 T T⁻¹ hT.posSemidef
  rw [integral_add (hx.comp_fst _) (hy.comp_snd _), integral_fun_fst f, integral_fun_snd g]
  simp only [f, g, probReal_univ, one_smul, integral_quadratic_multivariateGaussian _ _ _ _
    hS.posSemidef, integral_quadratic_multivariateGaussian _ _ _ _ hT.posSemidef,
    nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hS.isUnit),
    nonsing_inv_mul _ (T.isUnit_iff_isUnit_det.mp hT.isUnit), Matrix.trace_one, Fintype.card_fin]
  ring

/-- The five-variant truth has slope `1/2`, exposure effects `(a,a,0,0,0)` and direct effects
`(0,0,a,a,a)` with `a=1/10`.
Sources: Counterexample constructed here for Lin and Pan (2024), Assumptions 1–3. -/
def fiveTruth : Parameter 5 :=
  ⟨1 / 2, fun i ↦ if i.val < 2 then 1 / 10 else 0, fun i ↦ if i.val < 2 then 0 else 1 / 10⟩

/-- At positive sample size `n` the competing parameter has slope `n`, exposure effects
`b+r/n` and direct effects `(1/2-n)b`, where `b,r` are the five-variant truth's effects.
Sources: Counterexample constructed here for Lin and Pan (2024), Eq. (13). -/
def fiveAlternative (n : ℕ) : Parameter 5 :=
  ⟨n, fun i ↦ fiveTruth.exposure i + fiveTruth.direct i / n,
    fun i ↦ (fiveTruth.slope - n) * fiveTruth.exposure i⟩

/-- The example's covariance is `(I + 11ᵀ)/n` for positive `n`, for each of the two samples.
Sources: Counterexample constructed here for Lin and Pan (2024), Assumptions 2–3. -/
def fiveCovariance (n : ℕ) : M 5 :=
  (n : ℝ)⁻¹ • (1 + vecMulVec (1 : Fin 5 → ℝ) (star 1))

/-- The true invalid set is `{2,3,4}` in zero-based indexing. For every other three-element set,
there is no real slope fitting all its complementary outcome coefficients as pure exposure
multiples. This includes, and strengthens, the strict alternative-slope condition.
Sources: Counterexample constructed here for Lin and Pan (2024), Assumption 1. -/
theorem five_plurality : fiveTruth.invalid = {2,3,4} ∧
    ∀ A : Finset (Fin 5), A.card = 3 → A ≠ fiveTruth.invalid →
      ¬ ∃ t : ℝ, ∀ i ∉ A, fiveTruth.outcome i = t * fiveTruth.exposure i := by
  classical
  have hs : fiveTruth.invalid = {2,3,4} := by
    ext i; fin_cases i <;> norm_num [Parameter.invalid, fiveTruth]
  refine ⟨hs, fun A hcard hne ⟨t, ht⟩ ↦ hne ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcard, hs]; decide)
  intro i hi
  by_contra hout
  have h := ht i hout
  rw [hs] at hi
  fin_cases i <;> first | norm_num at hi; done | norm_num [Parameter.outcome, fiveTruth] at h

/-- At every positive integer sample size, the two-invalid competitor has invalid set `{0,1}`
and its entire outcome mean agrees with the five-variant truth.
Sources: Counterexample constructed here for Lin and Pan (2024), Eqs. (4) and (13). -/
theorem five_alternative_fit {n : ℕ} (hn : 0 < n) :
    (fiveAlternative n).invalid = {0,1} ∧ (fiveAlternative n).outcome = fiveTruth.outcome := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (1 / 2 : ℝ) - n ≠ 0 := by linarith
  constructor
  · ext i; fin_cases i <;> norm_num [Parameter.invalid, fiveAlternative, fiveTruth, hne]
  · funext i
    simp only [Parameter.outcome, fiveAlternative]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    ring

/-- For positive `n` the five-variant covariance is positive definite, with every entry between
`1/n` and `2/n`, inclusive.
Sources: Counterexample constructed here for Lin and Pan (2024), Assumption 3. -/
theorem five_covariance_bounds {n : ℕ} (hn : 0 < n) : (fiveCovariance n).PosDef ∧
    ∀ i j, 1 / (n : ℝ) ≤ fiveCovariance n i j ∧ fiveCovariance n i j ≤ 2 / (n : ℝ) := by
  constructor
  · exact (Matrix.PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)).smul (by positivity)
  · intro i j
    have h : 0 ≤ (n : ℝ)⁻¹ := by positivity
    by_cases hij : i = j <;> constructor <;>
      simp [fiveCovariance, vecMulVec, hij, div_eq_mul_inv] <;> linarith

private lemma five_covariance_inv {n : ℕ} (hn : 0 < n) : (fiveCovariance n)⁻¹ =
    (n : ℝ) • (1 - Matrix.of (fun _ _ : Fin 5 ↦ (1/6 : ℝ))) := by
  apply Matrix.inv_eq_left_inv
  unfold fiveCovariance
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, vecMulVec]

/-- Under the independent Gaussian laws at the five-variant truth, for every positive sample size
`n`, the expected deviance of the slope-`n` two-invalid competitor is `10 + 3/(200n)`.
Sources: Derived here for the likelihood of Lin and Pan (2024), Eqs. (11)–(13). -/
theorem five_expected_deviance {n : ℕ} (hn : 0 < n) :
    (∫ z, deviance (fiveCovariance n) (fiveCovariance n) z (fiveAlternative n)
      ∂sampleLaw fiveTruth (fiveCovariance n) (fiveCovariance n)) = 10 + 3 / (200 * n) := by
  have hp := (five_covariance_bounds hn).1
  rw [expected_deviance _ _ hp hp]
  simp only [deviance, (five_alternative_fit hn).2, Parameter.means, ofLp_toLp, sub_self,
    mulVec_zero, dotProduct_zero, add_zero, five_covariance_inv hn]
  norm_num [fiveAlternative, fiveTruth, dotProduct, mulVec, Fin.sum_univ_five, Matrix.one_apply]
  field_simp [show (n : ℝ) ≠ 0 by positivity]
  ring

private lemma prob_le_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hn : ∀ z, 0 ≤ D z) (hi : Integrable D P) (s : Set Ω) {t : ℝ} (ht : 0 < t)
    (hs : ∀ z ∈ s, t ≤ D z) : P.real s ≤ (∫ z, D z ∂P) / t := by
  apply (le_div_iff₀ ht).mpr
  calc
    P.real s * t ≤ P.real {z | t ≤ D z} * t :=
      mul_le_mul_of_nonneg_right (measureReal_mono (fun z hz ↦ hs z hz)) ht.le
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi t

private lemma const_div_log (c : ℝ) : Tendsto (fun n : ℕ ↦ c / Real.log n) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_apply] using
    (tendsto_const_nhds (x := c)).mul
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)

/-- With the five-variant truth, the two known covariances `(I + 11ᵀ)/n`, and candidate invalid
counts `{2,3}`, the probability that the true count `3` wins BIC tends to zero, even counting
ties in favor of `3`. The slope and nuisance coefficients range over all real values.
Sources: Counterexample derived here for Lin and Pan (2024), Theorem 1, using Eqs. (11)–(14). -/
theorem five_true_count_probability_tendsto_zero : Tendsto (fun n : ℕ ↦
    let S := fiveCovariance n
    (sampleLaw fiveTruth S S).real {z | bic n 3 S S z {p | p.invalid.card = 3} ≤
      bic n 2 S S z {p | p.invalid.card = 2}}) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ (const_div_log 11)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < n := by omega
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let S := fiveCovariance n
  have hS : S.PosDef := (five_covariance_bounds hpos).1
  let p := fiveAlternative n
  have htwo : p.invalid.card = 2 := by rw [(five_alternative_fit hpos).1]; decide
  have hthree : fiveTruth.invalid.card = 3 := by rw [five_plurality.1]; decide
  refine (prob_le_tail (sampleLaw fiveTruth S S) (fun z ↦ dev_nonneg hS hS z p)
    (dev_integrable fiveTruth p hS hS) _ hlog (fun z hz ↦ ?_)).trans ?_
  · have hlow := le_bic (S := S) (T := S) (n := n) (k := 3) (z := z)
        (F := {q | q.invalid.card = 3}) ⟨fiveTruth, hthree⟩ (fun q _ ↦ dev_nonneg hS hS z q)
    have hu := bic_le hS hS n 2 z (F := {q | q.invalid.card = 2}) (p := p) htwo
    change bic n 3 S S z _ ≤ bic n 2 S S z _ at hz
    norm_num at hlow hu
    linarith
  · rw [show (∫ z, deviance S S z p ∂sampleLaw fiveTruth S S) = 10 + 3 / (200 * n) from
      five_expected_deviance hpos]
    apply div_le_div_of_nonneg_right _ hlog.le
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have : 3 / (200 * (n : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

private lemma quad_sub_bound {W : M m} (h : W.PosSemidef) (x y : Fin m → ℝ) :
    (y-x) ⬝ᵥ W *ᵥ (y-x) ≤ 2 * (x ⬝ᵥ W *ᵥ x + y ⬝ᵥ W *ᵥ y) := by
  have hnn : 0 ≤ (x+y) ⬝ᵥ W *ᵥ (x+y) := by simpa using h.dotProduct_mulVec_nonneg (x+y)
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at hnn
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  linarith

private lemma three_point {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (p q : Parameter m)
    (z : E m × E m) : deviance S T p.means q ≤ 2 * (deviance S T z p + deviance S T z q) := by
  have hx := quad_sub_bound hS.inv.posSemidef (ofLp z.1 - p.exposure) (ofLp z.1 - q.exposure)
  have hy := quad_sub_bound hT.inv.posSemidef (ofLp z.2 - p.outcome) (ofLp z.2 - q.outcome)
  rw [show (ofLp z.1 - q.exposure) - (ofLp z.1 - p.exposure) = p.exposure - q.exposure by abel]
    at hx
  rw [show (ofLp z.2 - q.outcome) - (ofLp z.2 - p.outcome) = p.outcome - q.outcome by abel] at hy
  unfold deviance
  change _ + _ ≤ _
  dsimp only [Parameter.means, ofLp_toLp]
  linarith

/-- The BIC for a fixed invalid set `A` profiles the deviance over all parameter triples with
exactly this support and penalizes by `|A| log n`.
Sources: Lin and Pan (2024), Eqs. (13)–(14), separated by exact support. -/
def supportBIC (n : ℕ) (S T : M m) (z : E m × E m) (A : Finset (Fin m)) : ℝ :=
  bic n A.card S T z {q | q.invalid = A}

private lemma support_nonempty (A : Finset (Fin m)) :
    {q : Parameter m | q.invalid = A}.Nonempty := by
  classical
  refine ⟨⟨0, 0, fun i ↦ if i ∈ A then 1 else 0⟩, ?_⟩
  change Finset.univ.filter _ = A
  ext i
  by_cases h : i ∈ A <;> simp [h]

private lemma strict_selection {S T : M m} (hS : S.PosDef) (hT : T.PosDef) (p : Parameter m)
    (n : ℕ) (z : E m × E m) (A : Finset (Fin m)) {δ : ℝ}
    (hlog : 0 < Real.log n) (hgap : (2 * (p.invalid.card : ℝ) + 4) * Real.log n < δ * n)
    (hsep : A.card ≤ p.invalid.card → ∀ q : Parameter m, q.invalid = A →
      δ * n ≤ deviance S T p.means q) (hsmall : deviance S T z p < Real.log n) :
    supportBIC n S T z p.invalid < supportBIC n S T z A := by
  have hu := bic_le hS hT n p.invalid.card z (F := {q | q.invalid = p.invalid}) (p := p) rfl
  apply lt_of_le_of_lt hu
  by_cases h : A.card ≤ p.invalid.card
  · have hlow := le_bic (S := S) (T := T) (n := n) (k := A.card) (z := z) (support_nonempty A)
        (c := δ * n / 2 - deviance S T z p) (by
          intro q hq
          linarith [hsep h q hq, three_point hS hT p q z])
    apply lt_of_lt_of_le _ hlow
    have hpen : 0 ≤ (A.card : ℝ) * Real.log n := by positivity
    nlinarith
  · have hc : (p.invalid.card : ℝ) + 1 ≤ A.card := by exact_mod_cast (by omega :
        p.invalid.card + 1 ≤ A.card)
    have hlow := le_bic (S := S) (T := T) (n := n) (k := A.card) (z := z) (support_nonempty A)
        (fun q _ ↦ dev_nonneg hS hT z q)
    apply lt_of_lt_of_le _ hlow
    linarith [mul_le_mul_of_nonneg_right hc hlog.le]

/-- For any fixed finite number of variants, true parameter `p`, and family of candidate supports
`C` containing the true support, let exposure and outcome summaries have the independent normal
laws with the indicated true means and positive definite known covariances for positive `n`.
Suppose there is a fixed `δ > 0` such that at every positive `n` every fitted parameter with an
incorrect candidate support of size at most the true size has population-mean deviance at least
`δ n`, uniformly over all slopes and nuisance coefficients. Then the probability that the true
support strictly beats every other candidate by BIC tends to one. Thus every minimizer selects
that support and its size. Larger supports need no separation hypothesis.
Sources: Sufficient-condition repair derived here for Lin and Pan (2024), Theorem 1, selection
conclusions only; uniform separation is additional to the stated plurality condition. -/
theorem support_selection_of_uniform_separation (p : Parameter m) (S T : ℕ → M m)
    (C : Set (Finset (Fin m))) (htrue : p.invalid ∈ C)
    (hcov : ∀ n, 0 < n → (S n).PosDef ∧ (T n).PosDef)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ n, 0 < n → ∀ q : Parameter m, q.invalid ∈ C →
      q.invalid ≠ p.invalid → q.invalid.card ≤ p.invalid.card →
      δ * n ≤ deviance (S n) (T n) p.means q) :
    Tendsto (fun n : ℕ ↦ (sampleLaw p (S n) (T n)).real
      {z | p.invalid ∈ C ∧ ∀ A ∈ C, A ≠ p.invalid →
        supportBIC n (S n) (T n) z p.invalid < supportBIC n (S n) (T n) z A}) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hsep⟩ := hsep
  let c : ℝ := 2 * p.invalid.card + 4
  have hlim : Tendsto (fun n : ℕ ↦ c * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using (tendsto_const_nhds (x := c)).mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun _ : ℕ ↦ (1 : ℝ))
    (g := fun n : ℕ ↦ 1 - 2 * (m : ℝ) / Real.log n) _ tendsto_const_nhds _ _
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (const_div_log (2 * m))
  · filter_upwards [eventually_ge_atTop 2, hlim.eventually_lt_const hδ] with n hn hsepN
    have hn0 : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by positivity
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hgap : c * Real.log n < δ * n := by
      apply (div_lt_iff₀ hn').mp
      simpa [mul_div_assoc] using hsepN
    obtain ⟨hS, hT⟩ := hcov n hn0
    let P := sampleLaw p (S n) (T n)
    let D := fun z ↦ deviance (S n) (T n) z p
    let bad := {z | Real.log n ≤ D z}
    have hb : P.real bad ≤ (2 * m) / Real.log n := by
      refine (prob_le_tail P (fun z ↦ dev_nonneg hS hT z p) (dev_integrable p p hS hT) bad
        hlog (fun _ h ↦ h)).trans_eq ?_
      rw [expected_deviance _ _ hS hT]
      simp [deviance, Parameter.means]
    have hmeas : MeasurableSet bad := by
      apply measurableSet_le measurable_const
      dsimp [D, deviance, dotProduct, mulVec]
      fun_prop
    have hgood : 1 - 2 * (m : ℝ) / Real.log n ≤ P.real badᶜ := by
      rw [measureReal_compl hmeas, probReal_univ]; linarith
    refine hgood.trans (measureReal_mono ?_)
    intro z hz
    refine ⟨htrue, fun A hA hne ↦ strict_selection hS hT p n z A hlog hgap ?_ (lt_of_not_ge hz)⟩
    intro hc q hq
    exact hsep n hn0 q (hq ▸ hA) (hq ▸ hne) (hq ▸ hc)
  · exact Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end StatisticalGenetics.CisMR
