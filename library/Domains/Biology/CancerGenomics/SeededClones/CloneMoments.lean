/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutants
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
import Domains.Biology.CancerGenomics.JumpHoldBackward
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Probability.Moments.Variance

/-!
# Fixed-time distribution of a single clone

For birth and death rates `b, d ≥ 0`, the clone path is nonexplosive from every initial count
vector. From one founder, the count at each age `t ≥ 0` has the linear birth–death law. Writing
`λ = b - d`, its mean is `exp(λt)` and its variance is `(b + d) exp(λt) (exp(λt) - 1) / λ`
when `λ ≠ 0`. At equal rates the variance is `2 b t`.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MathlibExt.Probability.Process.EventJumpHold
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped ENNReal NNReal

/-- Count vectors for the two-coordinate representation of a single-type clone. -/
abbrev Counts := Fin 2 → ℕ
/-- Event rates for a single clone with birth rate `b` and death rate `d`. -/
abbrev rates (b d : ℝ≥0) := eventRate (cloneRates b d) 1
/-- Transition probabilities for the discrete jump chain of a clone. -/
abbrev jumps (b d : ℝ≥0) := jumpPMF (rates b d) (eventSucc 1) (eventRate_nonneg _ _)
/-- State-dependent holding rate in the concrete clone jump chain. -/
abbrev clock (b d : ℝ≥0) := holdRate (rates b d)

private theorem jump_drift (b d : ℝ≥0) (n : Counts) (f : Counts → ℝ) :
    clock b d n * ((∫ y, f y ∂(jumps b d n).toMeasure) - f n) =
      ∑ e, rates b d e n * (f (eventSucc 1 e n) - f n) := by
  by_cases h : totalRate (rates b d) n = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun e _ => eventRate_nonneg (cloneRates b d) 1 e n)).mp h
    simp [jumps, jumpPMF, h, PMF.toMeasure_pure, fun e => hz e (Finset.mem_univ e)]
  · have hm : Measurable (fun e => eventSucc 1 e n) := measurable_of_countable _
    rw [jumps, jumpPMF, dite_eq_right h, ← PMF.toMeasure_map _ _ hm,
      integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      PMF.integral_eq_sum, clock, holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h, mul_sub,
      Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnn : 0 ≤ totalRate (rates b d) n := Fintype.sum_nonneg fun i => eventRate_nonneg _ _ i n
    rw [eventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal
      (div_nonneg (eventRate_nonneg _ _ e n) hnn), smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ h]

private theorem rate_bound_step (b d : ℝ≥0) (n z : Counts) (hz : z ∈ (jumps b d n).support) :
    totalRate (rates b d) z ≤ totalRate (rates b d) n + totalRate (rates b d) 1 := by
  have hle : z ≤ n + 1 := by
    unfold jumps jumpPMF at hz
    split_ifs at hz
    · simpa [PMF.support_pure] using (show z = n from by simpa using hz) ▸ (le_self_add : n ≤ n + 1)
    · obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      intro i
      simp only [Pi.add_apply, Pi.one_apply, eventSucc]
      split_ifs <;> simp [Function.update_apply] <;> split_ifs <;> simp_all
      omega
  unfold totalRate
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have he (w : Counts) : rates b d e w = rates b d e 1 * (w e.2 : ℝ) := by
    simp [rates, eventRate]
  rw [he z, he n, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle e.2) (eventRate_nonneg _ _ _ _)

/-- The jump epochs of a clone tend to infinity almost surely from every initial count vector. -/
theorem nonexplosion (b d : ℝ≥0) (n : Counts) :
    ∀ᵐ ω ∂exactMeasure (cloneRates b d) 1, Tendsto (JumpHold.jumpTime (clock b d) n ω) atTop
      atTop := by
  let r := totalRate (rates b d)
  have hr (y : Counts) : 0 ≤ r y := Fintype.sum_nonneg fun e => eventRate_nonneg _ _ e y
  let V : Counts → ℝ≥0 := fun y => ⟨r y + 1, by linarith [hr y]⟩
  have hq (y : Counts) : clock b d y ≤ (V y : ℝ) := by
    change (if r y = 0 then 1 else r y) ≤ r y + 1
    split_ifs <;> linarith [hr y]
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := V) (P := jumps b d)
    (holdRate_pos _ (eventRate_nonneg _ _)) (hr 1) ?_ ?_ n
  · intro y
    let K := jumps b d y
    have hs : ∀ᵐ z ∂K.toMeasure, z ∈ K.support := by
      rw [← K.restrict_toMeasure_support]
      exact ae_restrict_mem K.support_countable.measurableSet
    have hb : ∫⁻ z, (V z : ℝ≥0∞) ∂K.toMeasure ≤ ENNReal.ofReal ((V y : ℝ) + r 1) := by
      refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((V y : ℝ) + r 1)) ?_)
        (by simp)
      filter_upwards [hs] with z hz
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change r z + 1 ≤ r y + 1 + r 1
      linarith [show r z ≤ r y + r 1 from rate_bound_step b d y z hz]
    have hp := (holdRate_pos (rates b d) (eventRate_nonneg _ _) y).le
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (add_nonneg hp (hr 1))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right (hq y) (hr 1)])
  · exact fun m => ⟨m, fun y hy => (hq y).trans (by exact_mod_cast hy.le)⟩

end

/-- Trajectory of a clone from a specified count vector, as a function of its sampled steps. -/
abbrev cpath (b d : ℝ≥0) (x : Counts) (w : Steps 1) (s : ℝ) := JumpHold.path (clock b d) x w s

/-- The clone state is jointly measurable in the observation time and its sampled steps. -/
lemma meas_cpath (b d : ℝ≥0) (x : Counts) : Measurable (fun p :
    ℝ × Steps 1 => cpath b d x p.2 p.1) := by
  classical
  let q := clock b d
  let P (k : ℕ) (p : ℝ × Steps 1) := p.1 < JumpHold.jumpTime q x p.2 k
  have hp (k : ℕ) : MeasurableSet {p | P k p} :=
    measurableSet_lt measurable_fst ((Finset.measurable_sum _ fun j _ => measurable_holdingTime q x
      j).comp measurable_snd)
  let E := {p | ∃ k, P k p}
  have he : MeasurableSet E := by simpa only [E, ofPred_exists] using MeasurableSet.iUnion hp
  change Measurable fun p => if h : p ∈ E then JumpHold.stateAt q (Nat.find h) x p.1 p.2 else x
  apply Measurable.dite (s := E) (f := fun p : E => JumpHold.stateAt q
    (Nat.find p.property) x p.val.1 p.val.2)
    (g := fun _ => x) _ measurable_const he
  exact Measurable.find (p := fun k (p : E) => P k p.val)
    (fun k => (JumpHold.measurable_stateAt k x).comp measurable_subtype_coe)
    (fun k => measurable_subtype_coe (hp k)) Subtype.property

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.Process.EventJumpHold
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

private lemma drift_pow (b d : ℝ≥0) (n : Counts) (h : ℝ) :
    clock b d n * ((∫ y, h ^ y 1 ∂(jumps b d n).toMeasure) - h ^ n 1) =
      (n 1 : ℝ) * h ^ (n 1 - 1) * (b * h ^ 2 - ((b : ℝ) + d) * h + d) := by
  rw [jump_drift b d n (fun y => h ^ y 1), Fintype.sum_prod_type, Fin.sum_univ_three]
  cases hN : n 1 with
  | zero => simp [Fin.sum_univ_two, rates, eventRate, cloneRates, eventSucc, Function.update_apply,
    hN]
  | succ k =>
    simp [Fin.sum_univ_two, rates, eventRate, cloneRates, eventSucc, Function.update_apply, hN,
      pow_succ]
    ring

/-- A solution of the scalar generating-function equation gives the clone generating function
starting at any count vector. -/
theorem clone_pgf_from (x : Counts) (b d : ℝ≥0) (u : ℝ → ℝ)
    (hbox : ∀ s, 0 ≤ s → u s ∈ Icc 0 1)
    (hd : ∀ s, 0 ≤ s → HasDerivAt u (b * u s ^ 2 - ((b : ℝ) + d) * u s + d) s)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, u 0 ^ (JumpHold.path (clock b d) x ω t 1) ∂exactMeasure (cloneRates b d) 1) =
      u t ^ x 1 := by
  let φ := fun (n : Counts) (s : ℝ) => u s ^ n 1
  have hu : ContinuousOn u (Ici 0) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hc (n : Counts) : ContinuousOn (φ n) (Ici 0) := hu.pow _
  have hb (n : Counts) (s : ℝ) (hs : 0 ≤ s) : ‖φ n s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg (hbox s hs).1 _ : 0 ≤ φ n s)]
    exact pow_le_one₀ (hbox s hs).1 (hbox s hs).2
  have hm (n : Counts) : ContinuousOn (fun s => ∫ y, φ y s ∂(jumps b d n).toMeasure) (Ici 0) := by
    have he : (fun s => ∫ y, φ y s ∂(jumps b d n).toMeasure) = fun s => (n 1 : ℝ) *
        u s ^ (n 1 - 1) * (b * u s ^ 2 - ((b : ℝ) + d) * u s + d) / clock b d n + φ n s := by
      funext s
      rw [← drift_pow, mul_div_cancel_left₀ _ (holdRate_pos _ (eventRate_nonneg _ _) n).ne']
      exact (sub_add_cancel _ _).symm
    rw [he]
    fun_prop (disch := assumption)
  have hdφ (n : Counts) (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (φ n)
      (clock b d n * ((∫ y, φ y s ∂(jumps b d n).toMeasure) - φ n s)) (Ici s) s := by
    unfold φ
    rw [drift_pow]
    exact ((hd s hs).fun_pow (n 1)).hasDerivWithinAt
  have h := JumpHold.integral_indicator_path_of_backward (K := jumps b d) (q := clock b d) (A := ∅)
    (g := fun y => φ y 0) (holdRate_pos _ (eventRate_nonneg _ _)) hc hb (by simp)
    (fun _ _ => rfl) hm (fun n _ => hdφ n) x ht (nonexplosion b d x)
  simpa [φ] using! h

private theorem clone_pgf_of_ode (b d : ℝ≥0) (u : ℝ → ℝ)
    (hbox : ∀ s, 0 ≤ s → u s ∈ Icc 0 1)
    (hd : ∀ s, 0 ≤ s → HasDerivAt u (b * u s ^ 2 - ((b : ℝ) + d) * u s + d) s)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, u 0 ^ cellCount (cloneRates b d) 1 1 ω t ∂exactMeasure (cloneRates b d) 1) = u t := by
  simpa [cellCount, initialState, clock, rates] using clone_pgf_from
    (initialState 1) b d u hbox hd ht

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- Integral of the exponential growth factor, continued through growth rate zero. -/
noncomputable def area (a t : ℝ) : ℝ := if a = 0 then t else (exp (a * t) - 1) / a

/-- Accumulated exponential growth is nonnegative at nonnegative ages. -/
lemma area_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ area a t := by
  unfold area
  split_ifs with h
  · exact ht
  · rcases lt_or_gt_of_ne h with ha | ha
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg ha.le ht))) ha.le
    · exact div_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg ha.le ht))) ha.le

private lemma exp_eq_area (a t : ℝ) : exp (a * t) = 1 + a * area a t := by
  by_cases h : a = 0
  · simp [h]
  · unfold area
    rw [ite_eq_right h]
    field_simp
    ring

/-- The derivative of the accumulated growth factor is the exponential growth factor. -/
lemma area_deriv (a t : ℝ) : HasDerivAt (area a) (exp (a * t)) t := by
  change HasDerivAt (fun s => area a s) _ t
  by_cases h : a = 0
  · simpa [area, h] using hasDerivAt_id' t
  · simp only [area, ite_eq_right h]
    convert ((((hasDerivAt_id' t).const_mul a).exp.sub_const 1).div_const a) using 1
    field_simp

/-- Single-founder birth–death probability generating function at a given age. -/
def gf (b d z t : ℝ) : ℝ :=
  1 - ((1 - z) * exp ((b - d) * t)) / (1 + (b * (1 - z)) * area (b - d) t)

private lemma denom_pos {b d z t : ℝ} (hb : 0 ≤ b) (hz : z ≤ 1) (ht : 0 ≤ t) :
    0 < 1 + b * (1 - z) * area (b - d) t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hz))
    (area_nonneg _ ht))

/-- The generating function takes the unit interval into itself at nonnegative times. -/
lemma gf_mem {b d z t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : z ∈ Icc 0 1) (ht : 0 ≤ t) :
    gf b d z t ∈ Icc 0 1 := by
  have hD := denom_pos (d := d) hb hz.2 ht
  have hx := sub_nonneg.mpr hz.2
  constructor
  · change 0 ≤ 1 - _ / _
    apply sub_nonneg.mpr
    apply (div_le_one hD).mpr
    rw [exp_eq_area]
    nlinarith [mul_nonneg (mul_nonneg hd hx) (area_nonneg (b - d) ht), hz.1]
  · unfold gf
    exact sub_le_self _ (div_nonneg (mul_nonneg hx (exp_pos _).le) hD.le)

/-- The single-founder generating function solves the birth–death backward equation. -/
lemma gf_deriv {b d z t : ℝ} (hb : 0 ≤ b) (hz : z ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (gf b d z) (b * gf b d z t ^ 2 - (b + d) * gf b d z t + d) t := by
  have hD := (denom_pos (d := d) hb hz ht).ne'
  have hE := (((hasDerivAt_id' t).const_mul (b - d)).exp).const_mul (1 - z)
  have hA := ((area_deriv (b - d) t).const_mul (b * (1 - z))).const_add 1
  convert ((hE.div hA hD).const_sub 1) using 1
  · rfl
  · unfold gf
    field_simp
    ring

private lemma exact_pgf (b d : ℝ≥0) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : 0 ≤ t) :
    (∫ ω, z ^ cellCount (cloneRates b d) 1 1 ω t ∂exactMeasure (cloneRates b d) 1) =
      gf b d z t := by
  have h0 : gf b d z 0 = z := by simp [gf, area]
  simpa only [h0] using clone_pgf_of_ode b d (gf b d z)
    (fun _ hs => gf_mem b.coe_nonneg d.coe_nonneg hz hs)
    (fun _ hs => gf_deriv b.coe_nonneg hz.2 hs) ht

open MathlibExt.Probability.LinearBirthDeath in
/-- The generating series of the explicit single-founder distribution equals the
backward-equation solution. -/
lemma hasSum_kendall_gf {b d z t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : z ∈ Icc 0 1) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => prob b d t n * z ^ n) (gf b d z t) := by
  have habs : |z| ≤ 1 := by simpa only [abs_of_nonneg hz.1] using hz.2
  have hD := denom_pos (d := d) hb hz.2 ht
  by_cases he : b = d
  · subst d
    convert hasSum_prob_mul_pow hb hb ht habs using 1
    have hc : (0 : ℝ) < 1 + b * t := by positivity
    have hc' : 0 < 1 + b * (1 - z) * t := by simpa [area] using hD
    have htail : 1 - b * t / (1 + b * t) * z = (1 + b * (1 - z) * t) / (1 + b * t) := by
      field_simp
      ring
    simp only [gf, area, sub_self, ↓reduceIte, zero_mul, exp_zero, mul_one, extinctionProb,
      geomRatio]
    rw [htail]
    generalize hC : 1 + b * (1 - z) * t = C at hc' ⊢
    field_simp [hc.ne', hc'.ne']
    rw [← hC]
    ring
  · convert hasSum_prob_mul_pow_of_ne hb hd ht he habs using 1
    unfold gf
    congr 1
    have ha := sub_ne_zero.mpr he
    have heq : b * (1 - z) * exp ((b - d) * t) + b * z - d =
        (b - d) * (1 + b * (1 - z) * area (b - d) t) := by
      simp only [area, ite_eq_right ha]; field_simp; ring
    rw [heq]
    field_simp

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.LinearBirthDeath
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

/-- Finite measures on the natural numbers with the same generating function on the unit interval
agree. -/
lemma ext_pgf {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z ∈ Icc (0 : ℝ) 1, (∫ n, z ^ n ∂μ) = ∫ n, z ^ n ∂ν) : μ = ν := by
  let F (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hm : MeasurableEmbedding F := ⟨(pow_right_strictAnti₀ hhalf.1 hhalf.2).injective,
    measurable_from_nat, fun s _ => ((Set.to_countable s).image F).measurableSet⟩
  have hb (n : ℕ) : F n ∈ Icc 0 1 := ⟨pow_nonneg hhalf.1.le _, pow_le_one₀ hhalf.1.le hhalf.2.le⟩
  have hs (ρ : Measure ℕ) : ρ.map F (Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hm.measurable measurableSet_Icc.compl]
    suffices F ⁻¹' (Icc 0 1)ᶜ = ∅ by rw [this, measure_empty]
    exact Set.eq_empty_iff_forall_notMem.mpr fun n hn => hn (hb n)
  apply hm.map_injective
  apply ext_of_forall_integral_pow_eq_of_compl_Icc (hs μ) (hs ν)
  intro k
  rw [integral_map hm.measurable.aemeasurable (continuous_pow k).aestronglyMeasurable,
    integral_map hm.measurable.aemeasurable (continuous_pow k).aestronglyMeasurable]
  simpa only [F, ← pow_mul, Nat.mul_comm k] using h (F k) (hb k)

private def kendallPMF (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : PMF ℕ := by
  refine ⟨fun n => ENNReal.ofReal (prob b d t n), ?_⟩
  have hs := hasSum_prob b.coe_nonneg d.coe_nonneg ht
  apply CompleteLattice.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => prob_nonneg b.coe_nonneg d.coe_nonneg ht n)
    hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

private theorem single_clone_law (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => cellCount (cloneRates b d) 1 1 ω t)
      (kendallPMF b d ht).toMeasure (exactMeasure (cloneRates b d) 1) := by
  have hX : AEMeasurable (fun w => cellCount (cloneRates b d) 1 1 w t)
    (exactMeasure (cloneRates b d) 1) :=
    ((measurable_pi_apply (1 : Fin 2)).comp ((meas_cpath b d (initialState 1)).comp
      (measurable_const.prodMk measurable_id))).aemeasurable
  refine ⟨hX, ext_pgf fun z hz => ?_⟩
  rw [integral_map hX measurable_from_nat.aestronglyMeasurable, exact_pgf b d hz ht,
    PMF.integral_eq_tsum (kendallPMF b d ht) (fun n => z ^ n)
      (MathlibExt.Probability.integrable_pow_of_abs_le_one (X := fun n : ℕ => n) measurable_id
        (show |z| ≤ 1 by simpa only [abs_of_nonneg hz.1] using hz.2))]
  rw [← (hasSum_kendall_gf b.coe_nonneg d.coe_nonneg hz ht).tsum_eq]
  apply tsum_congr
  intro n
  change _ = (ENNReal.ofReal (prob b d t n)).toReal * z ^ n
  rw [ENNReal.toReal_ofReal (prob_nonneg b.coe_nonneg d.coe_nonneg ht n)]

/-- A single founder has an integrable size with mean `exp ((b - d) * t)` at every nonnegative
age. -/
theorem single_clone_mean (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => (cellCount (cloneRates b d) 1 1 ω t : ℝ))
      (exactMeasure (cloneRates b d) 1) ∧
    (∫ ω, (cellCount (cloneRates b d) 1 1 ω t : ℝ) ∂exactMeasure (cloneRates b d) 1) =
      exp (((b : ℝ) - d) * t) := by
  let X := fun ω => cellCount (cloneRates b d) 1 1 ω t
  have hX := single_clone_law b d ht
  have hm : AEStronglyMeasurable (fun ω => (X ω : ℝ)) (exactMeasure (cloneRates b d) 1) :=
    (measurable_from_nat.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hs := hasSum_mul_prob b.coe_nonneg d.coe_nonneg ht
  have hL : (∫⁻ ω, ENNReal.ofReal (X ω : ℝ) ∂exactMeasure (cloneRates b d) 1) =
      ENNReal.ofReal (exp (((b : ℝ) - d) * t)) := by
    rw [hX.lintegral_comp (f := fun n : ℕ => ENNReal.ofReal (n :
      ℝ)) measurable_from_nat.aemeasurable,
      lintegral_countable', ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n)
        (prob_nonneg b.coe_nonneg d.coe_nonneg ht n)) hs.summable]
    apply tsum_congr
    intro n
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rfl
  constructor
  · refine ⟨hm, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_natCast]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Nat.cast_nonneg (X ω)) hm, hL,
      ENNReal.toReal_ofReal (exp_pos _).le]

end

section
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.LinearBirthDeath
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

private lemma kendall_parts {b d t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    geomRatio b d t = b * area (b - d) t / (1 + b * area (b - d) t) ∧
    1 - extinctionProb b d t = exp ((b - d) * t) / (1 + b * area (b - d) t) := by
  have hD : 0 < 1 + b * area (b - d) t := by linarith [mul_nonneg hb (area_nonneg (b - d) ht)]
  by_cases h : b = d
  · subst d
    have hn : (0 : ℝ) < 1 + b * t := by positivity
    simp only [geomRatio, extinctionProb, ↓reduceIte, sub_self, area, zero_mul, exp_zero,
      true_and]
    field_simp
    ring
  · have ha := sub_ne_zero.mpr h
    have hn := MathlibExt.Probability.LinearBirthDeath.denom_ne_zero hb ht h
    have hm : (1 + b * area (b - d) t) * (b - d) = b * exp ((b - d) * t) - d := by
      simp only [area, ite_eq_right ha]; field_simp; ring
    rw [one_sub_extinctionProb_of_ne hb ht h]
    simp only [geomRatio, ite_eq_right h, ← hm]
    have he : exp ((b - d) * t) - 1 = (b - d) * area (b - d) t := by rw [exp_eq_area]; ring
    rw [he]
    constructor <;> field_simp

/-- Raw second moment of the single-founder distribution, including the zero-growth case. -/
lemma hasSum_sq_prob {b d t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * prob b d t n)
      (exp ((b - d) * t) * (1 + 2 * (b * area (b - d) t))) := by
  let u := b * area (b - d) t
  let q := geomRatio b d t
  let c := (1 - extinctionProb b d t) * (1 - q)
  have hu : 0 ≤ u := mul_nonneg hb (area_nonneg _ ht)
  have h1 : 0 < 1 + u := by linarith
  obtain ⟨hq', hc'⟩ := kendall_parts (d := d) hb ht
  have hq : q = u / (1 + u) := hq'
  have htail : 1 - q = 1 / (1 + u) := by rw [hq]; field_simp; ring
  have hnorm : ‖q‖ < 1 := by
    rw [hq, Real.norm_of_nonneg (div_nonneg hu h1.le), div_lt_one h1]; linarith
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hg := hasSum_geometric_of_norm_lt_one hnorm
  have hs := ((hsq.add (hn.mul_left 2)).add hg).mul_left c
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert hs using 1
  · funext n
    simp only [Nat.cast_add, Nat.cast_one, prob, c, q]
    ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero]
    change exp ((b - d) * t) * (1 + 2 * u) = c * _
    unfold c
    rw [hc', htail, hq]
    change _ = (exp ((b - d) * t) / (1 + u) * (1 / (1 + u))) * _
    generalize he : 1 + u = D at h1 ⊢
    field_simp
    rw [← he]
    ring

/-- A summable nonnegative moment of the explicit count distribution is the same moment of the
concrete clone. -/
lemma single_clone_moment {g : ℕ → ℝ} {m t : ℝ} (b d : ℝ≥0) (ht : 0 ≤ t)
    (hg : ∀ n, 0 ≤ g n) (hs : HasSum (fun n => g n * prob b d t n) m) :
    let Y := fun ω => g (cellCount (cloneRates b d) 1 1 ω t)
    Integrable Y (exactMeasure (cloneRates b d) 1) ∧ (∫ ω, Y ω ∂exactMeasure (cloneRates b d) 1) =
      m := by
  let X := fun ω => cellCount (cloneRates b d) 1 1 ω t
  have hX := single_clone_law b d ht
  have hm : AEStronglyMeasurable (fun ω => g (X ω)) (exactMeasure (cloneRates b d) 1) :=
    (measurable_from_nat.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hp n := mul_nonneg (hg n) (prob_nonneg b.coe_nonneg d.coe_nonneg ht n)
  have hL :
      (∫⁻ ω, ENNReal.ofReal (g (X ω)) ∂exactMeasure (cloneRates b d) 1) = ENNReal.ofReal m := by
    rw [hX.lintegral_comp (f := fun n => ENNReal.ofReal (g n)) measurable_from_nat.aemeasurable,
      lintegral_countable', ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hp hs.summable]
    apply tsum_congr
    intro n
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.ofReal_mul (hg n)]
    rfl
  constructor
  · refine ⟨hm, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_of_nonneg (hg _)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hg (X ω)) hm, hL,
      ENNReal.toReal_ofReal (hs.tsum_eq ▸ tsum_nonneg hp)]

/-- The single-founder count has a finite second moment and the birth–death variance, including
at equal rates. -/
theorem single_clone_variance (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    let Y := fun ω => (cellCount (cloneRates b d) 1 1 ω t : ℝ)
    let μ := exactMeasure (cloneRates b d) 1
    MemLp Y 2 μ ∧ Var[Y; μ] = ((b : ℝ) + d) * exp (((b : ℝ) - d) * t) * area ((b : ℝ) - d) t := by
  dsimp only
  have h2 := single_clone_moment b d ht (fun n : ℕ => sq_nonneg (n : ℝ))
    (hasSum_sq_prob b.coe_nonneg ht)
  have h1 := single_clone_mean b d ht
  have hL := (memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).2 h2.1
  refine ⟨hL, ?_⟩
  rw [variance_eq_sub hL]
  change (∫ ω, (cellCount (cloneRates b d) 1 1 ω t : ℝ) ^ 2 ∂exactMeasure (cloneRates b d) 1) - _ =
    _
  rw [h2.2, h1.2]
  have he := exp_eq_area ((b : ℝ) - d) t
  linear_combination -exp (((b : ℝ) - d) * t) * he

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
