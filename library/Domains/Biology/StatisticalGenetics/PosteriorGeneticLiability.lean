/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Posterior genetic liability in the liability-threshold family model

The Gaussian liability-threshold model of an offspring, its two parents and `n` full siblings:
the family covariance and law, the liabilities, the events of observed case-control status
configurations, and the lookup table of posterior mean offspring genetic liability.

For a fixed observation mask, the table evaluated at the observed statuses is a version of
conditional expectation. With only the offspring's own status, the two conditional means give
an affine function of the case indicator.

## References

* [M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price, *Liability threshold
  modeling of case-control status and family history of disease increases association power*
  (Results, “Overview of methods”; Methods, Equation 1)][hujoel2020liability].
-/

namespace WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability

@[expose] public section

abbrev FamilySpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 4))

/-- Coordinates are offspring environment, offspring genetics, two parental liabilities,
then the liabilities of `n` full siblings. The variances are `1 - h2` (environment), `h2`
(genetics) and `1` (each parent and sibling). The environment coordinate has covariance `0` with
every other coordinate, the two parents have covariance `0` with each other, and any other two
distinct coordinates have covariance `h2 / 2`. For `n = 1` this is the five-dimensional family
covariance matrix of Hujoel et al. (2020), Methods, Equation 1. -/
noncomputable def familyCovariance (n : ℕ) (h2 : ℝ) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 0 then 1 - h2 else if i.val = 1 then h2 else 1
    else if i.val = 0 ∨ j.val = 0 then 0
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 0
    else h2 / 2

noncomputable def familyLaw (n : ℕ) (h2 : ℝ) : Measure (FamilySpace n) :=
  multivariateGaussian 0 (familyCovariance n h2)

/-- Individual coordinates are offspring, parent 1, parent 2, then full siblings. The liability of
individual `i` for a family vector `x` is `x 0 + x 1` (environment plus genetics) for the
offspring (`i = 0`), and the coordinate `x (i + 1)` for parent 1, parent 2 and the full
siblings. -/
def familyLiability (n : ℕ) (i : Fin (n + 3)) (x : FamilySpace n) : ℝ :=
  if i.val = 0 then x 0 + x 1 else x i.succ

abbrev StatusConfiguration (n : ℕ) := (Fin (n + 3) → Option Bool) × Option Bool

/-- The set of family vectors `x` in which every recorded status agrees with the threshold rule
at `t` (individual `i` is a case iff `t ≤ familyLiability n i x`), and, when the second component
is recorded, at least one full sibling is affected (`some true`) or none is (`some false`);
`none` omits an observation. The second component can be used without any individual sibling
statuses. -/
noncomputable def statusEvent (n : ℕ) (t : ℝ) (c : StatusConfiguration n) :
    Set (FamilySpace n) :=
  {x | (∀ i, match c.1 i with
      | none => True
      | some true => caseInd (familyLiability n i) t x = 1
      | some false => caseInd (familyLiability n i) t x = 0) ∧
    (match c.2 with
      | none => True
      | some true => ∃ i : Fin n, t ≤ x (i.addNat 4)
      | some false => ∀ i : Fin n, x (i.addNat 4) < t)}

open Classical in
noncomputable def observedStatuses (n : ℕ) (t : ℝ) (observed : Fin (n + 3) → Bool)
    (observeSiblingAggregate : Bool) (x : FamilySpace n) : StatusConfiguration n :=
  (fun i => if observed i then
      some (decide (caseInd (familyLiability n i) t x = 1)) else none,
    if observeSiblingAggregate then
      some (decide (∃ i : Fin n, t ≤ x (i.addNat 4))) else none)

/-- The lookup table integrates offspring genetics against the truncated family Gaussian law.
Entries for zero-probability events have no posterior interpretation. -/
noncomputable def posteriorTable (n : ℕ) (h2 t : ℝ) (c : StatusConfiguration n) : ℝ :=
  ∫ x, x 1 ∂cond (familyLaw n h2) (statusEvent n t c)

end

-- The common family factor and the parental contrast give two rank-one terms.
-- The contrast cancels the common covariance between the unrelated parents.
private theorem familyCovariance_psd (n : ℕ) {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    (familyCovariance n h).PosSemidef := by
  let u (i : Fin (n + 4)) : ℝ := if i.val = 0 then 0 else 1
  let v (i : Fin (n + 4)) : ℝ := if i.val = 2 then 1 else if i.val = 3 then -1 else 0
  let d (i : Fin (n + 4)) : ℝ :=
    if i.val = 1 then h / 2 else if i.val ≤ 3 then 1 - h else 1 - h / 2
  have hd : (Matrix.diagonal d).PosSemidef := .diagonal fun i => by
    dsimp [d]
    split_ifs <;> linarith
  have hsplit : familyCovariance n h = Matrix.diagonal d +
      (h / 2) • (Matrix.vecMulVec u (star u) + Matrix.vecMulVec v (star v)) := by
    ext i j
    simp only [familyCovariance, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec,
      Matrix.of_apply, Matrix.diagonal_apply, Pi.star_apply, star_trivial, smul_eq_mul, u, v, d]
    by_cases hij : i = j
    · subst j
      split_ifs <;> first | omega | ring
    · simp only [hij, ↓reduceIte]
      split_ifs <;> first | omega | ring
  rw [hsplit]
  exact hd.add (((Matrix.posSemidef_vecMulVec_self_star u).add
    (Matrix.posSemidef_vecMulVec_self_star v)).smul (show 0 ≤ h / 2 by linarith))

private theorem family_marginals {n : ℕ} {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (hS : (familyCovariance n h).PosSemidef) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → FamilySpace n} (hl : HasLaw X (familyLaw n h) μ) :
    (∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] = familyCovariance n h i j) ∧
    HasLaw (fun ω => X ω 1) (gaussianReal 0 h.toNNReal) μ ∧
    HasLaw (fun ω => X ω 0) (gaussianReal 0 (1 - h).toNNReal) μ ∧
    IndepFun (fun ω => X ω 1) (fun ω => X ω 0) μ ∧
    (∀ i, HasLaw (fun ω => familyLiability n i (X ω)) (gaussianReal 0 1) μ) := by
  have hc (i j : Fin (n + 4)) : cov[fun ω => X ω i, fun ω => X ω j; μ] =
      familyCovariance n h i j :=
    (hl.covariance_fun_comp (f := fun x => x i) (g := fun x => x j) (by fun_prop)
      (by fun_prop)).trans (covariance_eval_multivariateGaussian hS i j)
  have hm (i : Fin (n + 4)) := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : FamilySpace n)) (i := i) hS).fun_comp_hasLaw hl
  have hG : HasLaw (fun ω => X ω 1) (gaussianReal 0 h.toNNReal) μ := by
    simpa [familyCovariance] using hm 1
  have hE : HasLaw (fun ω => X ω 0) (gaussianReal 0 (1 - h).toNNReal) μ := by
    simpa [familyCovariance] using hm 0
  have hGE : HasGaussianLaw (fun ω => (X ω 1, X ω 0)) μ :=
    (show HasLaw X (multivariateGaussian 0 (familyCovariance n h)) μ from hl).hasGaussianLaw.map_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).prod (EuclideanSpace.proj (𝕜 := ℝ) 0))
  have hind := hGE.indepFun_of_covariance_eq_zero (by simpa [familyCovariance] using hc 1 0)
  refine ⟨hc, hG, hE, hind, fun i => ?_⟩
  by_cases hi : i.val = 0
  · simp only [familyLiability, hi, ↓reduceIte]
    refine ⟨hE.aemeasurable.add hG.aemeasurable, ?_⟩
    have hv : (1 - h).toNNReal + h.toNNReal = 1 := by
      rw [← Real.toNNReal_add (sub_nonneg.mpr h₁) h₀, sub_add_cancel, Real.toNNReal_one]
    simpa [Pi.add_def, hv] using gaussianReal_add_gaussianReal_of_indepFun hind.symm hE hG
  · have hs : i.succ.val ≠ 1 := by simp [Fin.val_succ, hi]
    simpa [familyLiability, hi, familyCovariance, hs, Fin.val_succ] using hm i.succ

private theorem measurable_liability (n : ℕ) (i : Fin (n + 3)) :
    Measurable (familyLiability n i) := by
  unfold familyLiability
  split_ifs <;> fun_prop

private theorem measurableSet_statusEvent (n : ℕ) (t : ℝ) (c : StatusConfiguration n) :
    MeasurableSet (statusEvent n t c) := by
  simp only [statusEvent, Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable (caseInd (familyLiability n i) t) :=
      measurable_const.indicator (measurableSet_case (measurable_liability n i) t)
    cases c.1 i with
    | none => exact MeasurableSet.univ
    | some b => cases b <;> exact measurableSet_eq_fun hm measurable_const
  · cases c.2 with
    | none => exact MeasurableSet.univ
    | some b =>
      cases b
      · simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
      · simp only [Set.ofPred_exists]
        exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (by fun_prop)

-- Only the recorded comparisons affect the fiber; an unrecorded comparison contributes no test.
private theorem statusEvent_observed (n : ℕ) (t : ℝ) (mask : Fin (n + 3) → Bool) (agg : Bool)
    (x : FamilySpace n) :
    statusEvent n t (observedStatuses n t mask agg x) =
      (observedStatuses n t mask agg) ⁻¹' {observedStatuses n t mask agg x} := by
  classical
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, observedStatuses, Prod.mk.injEq, funext_iff,
    statusEvent, Set.mem_ofPred_eq]
  apply and_congr
  · apply forall_congr'
    intro i
    cases mask i <;> by_cases hx : t ≤ familyLiability n i x <;>
      by_cases hy : t ≤ familyLiability n i y <;> simp [caseInd, hx, hy]
  · cases agg <;> by_cases hx : ∃ i : Fin n, t ≤ x (i.addNat 4) <;>
      simp [hx, not_exists, not_le]

private theorem posteriorTable_pullback {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {h t : ℝ} {X : Ω → FamilySpace n} (hl : HasLaw X (familyLaw n h) μ)
    (c : StatusConfiguration n) :
    (∫ ω, X ω 1 ∂cond μ (X ⁻¹' statusEvent n t c)) = posteriorTable n h t c := by
  have hs := measurableSet_statusEvent n t c
  simp only [posteriorTable, ← hl.map_eq, ProbabilityTheory.cond, integral_smul_measure,
    Measure.map_apply_of_aemeasurable hl.aemeasurable hs,
    setIntegral_map hs (f := fun x : FamilySpace n => x 1) (by fun_prop) hl.aemeasurable]

-- On a positive-mass fiber, a conditional expectation is constant and integrates to the
-- same value as the original variable, so its value is the conditional mean on that fiber.
private theorem condExp_on_fiber {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → α}
    (hY : Measurable Y) {f : Ω → ℝ} (hf : Integrable f μ) (ω : Ω)
    (hpos : μ (Y ⁻¹' {Y ω}) ≠ 0) :
    μ[f | MeasurableSpace.comap Y inferInstance] ω = ∫ z, f z ∂cond μ (Y ⁻¹' {Y ω}) := by
  let m := MeasurableSpace.comap Y inferInstance
  let s := Y ⁻¹' {Y ω}
  have hs : MeasurableSet[m] s := ⟨_, measurableSet_singleton _, rfl⟩
  have heq : Set.EqOn (μ[f | m]) (fun _ => μ[f | m] ω) s := fun _ hz =>
    stronglyMeasurable_condExp.factorsThrough hz
  have hi := setIntegral_condExp hY.comap_le hf hs
  rw [setIntegral_congr_fun (hY.comap_le s hs) heq, setIntegral_const, smul_eq_mul] at hi
  change _ = ∫ z, f z ∂cond μ s
  have hμ : μ.real s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hpos
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    smul_eq_mul, ← hi, inv_mul_cancel_left₀ hμ]

-- Countably many observations have no null fibers except on a null set.
private theorem ae_nonnull_fiber {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    (μ : Measure Ω) (Y : Ω → α) : ∀ᵐ ω ∂μ, μ (Y ⁻¹' {Y ω}) ≠ 0 := by
  have h : ∀ᵐ ω ∂μ, ∀ a : α, μ (Y ⁻¹' {a}) = 0 → Y ω ≠ a := by
    refine ae_all_iff.2 fun a => ?_
    by_cases ha : μ (Y ⁻¹' {a}) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp ha] with ω hω
      exact fun _ => hω
    · exact ae_of_all _ fun _ h₀ => (ha h₀).elim
  exact h.mono fun ω hω h₀ => hω _ h₀ rfl

-- Centering the genetic component turns its covariance with the case indicator into its
-- integral over the cases. The integral over the controls is then its negative.
private theorem threshold_means {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G L : Ω → ℝ} {h t : ℝ}
    (hGL : HasGaussianLaw (fun ω => (G ω, L ω)) μ) (hL : HasLaw L (gaussianReal 0 1) μ)
    (hm : Measurable L) (hzero : μ[G] = 0) (hc : cov[G, L; μ] = h) :
    (∫ ω, G ω ∂cond μ {ω | t ≤ L ω}) = h * thresholdDensity t / prevalence t ∧
    (∫ ω, G ω ∂cond μ {ω | L ω < t}) = -(h * thresholdDensity t) / (1 - prevalence t) := by
  let s := {ω | t ≤ L ω}
  have hs : MeasurableSet s := measurableSet_case hm t
  have hI : G * caseInd L t = s.indicator G := by
    ext ω
    by_cases hω : t ≤ L ω <;> simp [s, caseInd, hω]
  have hcase := covariance_caseInd hGL hL hm t
  rw [covariance_eq_sub hGL.fst.memLp_two (memLp_caseInd hm t 2), hzero, zero_mul, sub_zero,
    hc, hI, integral_indicator hs] at hcase
  have hctrl := integral_add_compl hs (hGL.fst.memLp_two.integrable one_le_two)
  rw [hzero, hcase] at hctrl
  have hset : {ω | L ω < t} = sᶜ := by ext; simp [s]
  have hK : μ.real s = prevalence t := measureReal_case hL t
  have hK' : μ.real sᶜ = 1 - prevalence t := (measureReal_compl_case hm).trans (by rw [hK])
  change (∫ ω, G ω ∂cond μ s) = _ ∧ _
  rw [hset]
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    hK, hK', smul_eq_mul, hcase, show (∫ ω in sᶜ, G ω ∂μ) = -(h * thresholdDensity t) by linarith,
    div_eq_inv_mul, and_self]

-- The case indicator has just two nonnull fibers. Interpolating their means gives the slope.
private theorem statusOnly_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G L : Ω → ℝ} {t a : ℝ} (hG : Integrable G μ) (hm : Measurable L)
    (hL : HasLaw L (gaussianReal 0 1) μ)
    (hcase : (∫ ω, G ω ∂cond μ {ω | t ≤ L ω}) = a / prevalence t)
    (hctrl : (∫ ω, G ω ∂cond μ {ω | L ω < t}) = -a / (1 - prevalence t)) :
    μ[G | MeasurableSpace.comap (caseInd L t) (borel ℝ)] =ᵐ[μ]
      fun ω => -a / (1 - prevalence t) + (a / (prevalence t * (1 - prevalence t))) *
        caseInd L t ω := by
  let Y := caseInd L t
  have hY : Measurable Y := measurable_const.indicator (measurableSet_case hm t)
  have hK := measureReal_case hL t
  have hK₀ := (prevalence_pos t).ne'
  have hK₁ := (sub_pos.mpr (prevalence_lt_one t)).ne'
  refine ae_of_all _ fun ω => ?_
  change μ[G | MeasurableSpace.comap Y inferInstance] ω = _
  by_cases hω : t ≤ L ω
  · have hs : Y ⁻¹' {Y ω} = {z | t ≤ L z} := by
      ext z
      by_cases hz : t ≤ L z <;> simp [Y, caseInd, hz, hω]
    have hp : μ (Y ⁻¹' {Y ω}) ≠ 0 := by rwa [hs, ← measureReal_ne_zero_iff, hK]
    rw [condExp_on_fiber hY hG ω hp, hs, hcase]
    simp only [caseInd, Set.indicator_of_mem (show ω ∈ {z | t ≤ L z} from hω), mul_one]
    field_simp
    ring
  · have hs : Y ⁻¹' {Y ω} = {z | L z < t} := by
      ext z
      by_cases hz : t ≤ L z <;> simp [Y, caseInd, hz, hω, ← not_le]
    have hcompl : {z | L z < t} = {z | t ≤ L z}ᶜ := by ext; simp
    have hp : μ (Y ⁻¹' {Y ω}) ≠ 0 := by
      rwa [hs, hcompl, ← measureReal_ne_zero_iff, measureReal_compl_case hm, hK]
    rw [condExp_on_fiber hY hG ω hp, hs, hctrl]
    simp [caseInd, hω]

-- Conditioning on a finite observation amounts to conditioning on its realized fiber.
private theorem posterior_lookup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {h t : ℝ} {X : Ω → FamilySpace n} (hm : Measurable X)
    (hl : HasLaw X (familyLaw n h) μ) (hG : Integrable (fun ω => X ω 1) μ)
    (mask : Fin (n + 3) → Bool) (agg : Bool) :
    μ[fun ω => X ω 1 | MeasurableSpace.comap (fun ω => observedStatuses n t mask agg (X ω)) ⊤]
      =ᵐ[μ] fun ω => posteriorTable n h t (observedStatuses n t mask agg (X ω)) := by
  let : MeasurableSpace (StatusConfiguration n) := ⊤
  let Y := fun ω => observedStatuses n t mask agg (X ω)
  have hf (ω : Ω) : Y ⁻¹' {Y ω} = X ⁻¹' statusEvent n t (Y ω) := by
    rw [statusEvent_observed n t mask agg (X ω)]
    rfl
  have hY : Measurable Y := measurable_to_countable fun ω =>
    hf ω ▸ (measurableSet_statusEvent n t (Y ω)).preimage hm
  filter_upwards [ae_nonnull_fiber μ Y] with ω hω
  rw [condExp_on_fiber hY hG ω hω, hf, posteriorTable_pullback hl]

/-- **Posterior mean genetic liability given observed case-control status and family history.**
For the Gaussian liability-threshold model with `0 < h2 < 1`, the posterior is the conditional
expectation of offspring genetics with respect to the observed binary statuses. It is obtained
by looking up their configuration in the truncated Gaussian integral table. Observation masks
are fixed; unobserved statuses impose no constraints. Any finite number of full siblings may
be included, individually or through the event that at least one is affected. With one sibling,
`familyCovariance 1 h2` is exactly the five-coordinate model of Methods, Equation 1.

Conditional expectations agree almost everywhere. The pointwise event-conditioned identity
is asserted only for configurations of positive probability. Measurability is the background
condition needed to interpret the random vector and its observed statuses. With no family
history the case and control means are respectively `h2 * φ(t) / K` and
`-h2 * φ(t) / (1 - K)`, and the status-only posterior is affine in the case indicator.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”) and
Methods (Equation 1), https://doi.org/10.1038/s41588-020-0613-6. -/
public theorem posterior_genetic_liability
    (n : ℕ) (h2 t : ℝ) (hh2_pos : 0 < h2) (hh2_lt_one : h2 < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → FamilySpace n) (hX : Measurable X) (hmodel : HasLaw X (familyLaw n h2) μ) :
    (familyCovariance n h2).PosSemidef ∧
    (∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] = familyCovariance n h2 i j) ∧
    HasLaw (fun ω => X ω 1) (gaussianReal 0 h2.toNNReal) μ ∧
    HasLaw (fun ω => X ω 0) (gaussianReal 0 (1 - h2).toNNReal) μ ∧
    IndepFun (fun ω => X ω 1) (fun ω => X ω 0) μ ∧
    (∀ i, HasLaw (fun ω => familyLiability n i (X ω)) (gaussianReal 0 1) μ) ∧
    μ.real {ω | t ≤ familyLiability n 0 (X ω)} = prevalence t ∧
    prevalence t = 1 - cdf (gaussianReal 0 1) t ∧
    (∀ (observed : Fin (n + 3) → Bool) (observeSiblingAggregate : Bool),
      condExp (MeasurableSpace.comap
        (fun ω => observedStatuses n t observed observeSiblingAggregate (X ω)) ⊤)
        μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => posteriorTable n h2 t
        (observedStatuses n t observed observeSiblingAggregate (X ω))) ∧
    (∀ c : StatusConfiguration n, μ (X ⁻¹' statusEvent n t c) ≠ 0 →
      IsProbabilityMeasure (cond μ (X ⁻¹' statusEvent n t c)) ∧
      (∫ ω, X ω 1 ∂cond μ (X ⁻¹' statusEvent n t c)) = posteriorTable n h2 t c) ∧
    (∫ ω, X ω 1 ∂cond μ {ω | t ≤ familyLiability n 0 (X ω)}) =
      h2 * thresholdDensity t / prevalence t ∧
    (∫ ω, X ω 1 ∂cond μ {ω | familyLiability n 0 (X ω) < t}) =
      -(h2 * thresholdDensity t) / (1 - prevalence t) ∧
    (condExp (MeasurableSpace.comap
      (caseInd (fun ω => familyLiability n 0 (X ω)) t) (borel ℝ))
      μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => -(h2 * thresholdDensity t) / (1 - prevalence t) +
        (h2 * thresholdDensity t / (prevalence t * (1 - prevalence t))) *
          caseInd (fun ω => familyLiability n 0 (X ω)) t ω) := by
  have hS := familyCovariance_psd n hh2_pos.le hh2_lt_one.le
  obtain ⟨hc, hG, hE, hind, hmarg⟩ := family_marginals hh2_pos.le hh2_lt_one.le hS hmodel
  let G := fun ω => X ω 1
  let E := fun ω => X ω 0
  let L := fun ω => familyLiability n 0 (X ω)
  have hm : Measurable L := (measurable_liability n 0).comp hX
  have hsum : L = fun ω => G ω + E ω := by ext; simp [L, G, E, familyLiability, add_comm]
  have hGL : HasGaussianLaw (fun ω => (G ω, L ω)) μ :=
    hsum ▸ hasGaussianLaw_liability hG.hasGaussianLaw hE.hasGaussianLaw hind
  have hcov : cov[G, L; μ] = h2 := by
    rw [hsum, covariance_liability hG.hasGaussianLaw.memLp_two hE.hasGaussianLaw.memLp_two hind,
      hG.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hh2_pos.le]
  have hzero : μ[G] = 0 := hG.integral_eq.trans integral_id_gaussianReal
  obtain ⟨hcase, hctrl⟩ := threshold_means (t := t) hGL (hmarg 0) hm hzero hcov
  have hi : Integrable G μ := hGL.fst.memLp_two.integrable one_le_two
  exact ⟨hS, hc, hG, hE, hind, hmarg, measureReal_case (hmarg 0) t, cdf_gaussianReal_neg t,
    posterior_lookup hX hmodel hi, fun c hp =>
      ⟨cond_isProbabilityMeasure hp, posteriorTable_pullback hmodel c⟩,
    hcase, hctrl, statusOnly_affine hi hm (hmarg 0) hcase hctrl⟩

end WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
