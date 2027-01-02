/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Components

/-!
# Removing the origin from boundary limits

A continuous lower approximation to the log-total drift assigns a small extra weight to
the least corrected rate. At zero its value is positive, and on each axis it converges to
the resident rate. The limit has nonpositive integral, which rules out mass at zero.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory} {μ : Fin 3 → ProbabilityMeasure State}
  {ν : ProbabilityMeasure State} {δ : ℝ}

/-- Total population is continuous on the closed orthant. -/
public theorem continuous_total : Continuous total := by unfold total; fun_prop

private def least (d : KolmogorovData) (x : State) : ℝ :=
  min (correctedGrowth d 0 x) (min (correctedGrowth d 1 x) (correctedGrowth d 2 x))

private def weighted (d : KolmogorovData) (x : State) : ℝ :=
  ∑ i, (x i : ℝ) * correctedGrowth d i x

private def lower (d : KolmogorovData) (δ : ℝ) (x : State) : ℝ :=
  (weighted d x + δ * least d x) / (total x + δ)

private def atLimit (d : KolmogorovData) (x : State) : ℝ :=
  if total x = 0 then least d x else weighted d x / total x

private theorem lower_bound (d : KolmogorovData) (hδ : 0 < δ) (x : State) (hx : 0 < total x) :
    lower d δ x ≤ logDrift d 0 1 x := by
  have hl (i : Fin 3) : least d x ≤ correctedGrowth d i x := by
    fin_cases i <;> simp [least]
  have he : total x * least d x ≤ weighted d x := by
    rw [total, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (x i).coe_nonneg
  refine le_trans ?_ (total_lower d (x := x) hx)
  change (weighted d x + δ * least d x) / (total x + δ) ≤ weighted d x / total x
  rw [div_le_div_iff₀ (by positivity) hx]
  linarith [mul_le_mul_of_nonneg_left he hδ.le]

private theorem lower_control (d : KolmogorovData) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ x, |lower d δ x| ≤ C * growthControl d x := by
  obtain ⟨C, _, _, h, _⟩ := noise_bound d
  refine ⟨C, fun δ hδ x => ?_⟩
  let B := C * growthControl d x
  have hn : 0 ≤ total x := Finset.sum_nonneg fun i _ => (x i).coe_nonneg
  have hm : |least d x| ≤ B := by
    have h₀ := h x 0
    have h₁ := h x 1
    have h₂ := h x 2
    unfold least B
    grind
  have hw : |weighted d x| ≤ total x * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [total, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (x i).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (h x i) (x i).coe_nonneg
  have hp := add_pos_of_nonneg_of_pos hn hδ
  rw [lower, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hδ, mul_comm _ (total x + δ), add_mul]
  exact add_le_add hw (mul_le_mul_of_nonneg_left hm hδ.le)

private theorem lower_tendsto (d : KolmogorovData) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop (𝓝 0)) (x : State) :
    Tendsto (fun n => lower d (a n) x) atTop (𝓝 (atLimit d x)) := by
  by_cases hx : total x = 0
  · have hw : weighted d x = 0 := by
      apply Finset.sum_eq_zero
      intro i h
      have h₁ : (x i : ℝ) ≤ total x := Finset.single_le_sum (f := fun j => (x j : ℝ))
        (fun j _ => (x j).coe_nonneg) h
      rw [le_antisymm (h₁.trans_eq hx) (x i).coe_nonneg, zero_mul]
    simp only [lower, atLimit, hx, hw, zero_add, ite_true]
    exact tendsto_const_nhds.congr fun n => (mul_div_cancel_left₀ _ (ha n).ne').symm
  have h := ((ht.mul_const (least d x)).const_add (weighted d x)).div
    (ht.const_add (total x)) (by simpa using hx)
  rw [zero_mul, add_zero, add_zero] at h
  rw [atLimit, ite_eq_right hx]
  exact h.congr fun n => Pi.div_apply _ _ n

private theorem mean_limit (hd : StandingAssumptions d)
    (h : Attained d P Finset.univ total ν) :
    Integrable (atLimit d) (ν : Measure State) ∧ (∫ x, atLimit d x ∂(ν : Measure State)) ≤ 0 := by
  obtain ⟨C, hc⟩ := lower_control d
  obtain ⟨a, _, ha, ht⟩ : ∃ a : ℕ → ℝ, StrictAnti a ∧ (∀ n, 0 < a n) ∧
      Tendsto a atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  have hg := (h.law hd).2.const_mul C
  have ct := continuous_total
  have cg := corrected_continuous hd
  have cf (n) : Continuous (lower d (a n)) := by
    unfold lower
    apply Continuous.div
    · unfold weighted least
      fun_prop
    · fun_prop
    · intro x
      exact (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (x i).coe_nonneg)
        (ha n)).ne'
  have hm n := (cf n).aestronglyMeasurable (μ := (ν : Measure State))
  have hl := lower_tendsto d ha ht
  have he : ∀ᵐ x ∂(ν : Measure State),
      Tendsto (fun n => lower d (a n) x) atTop (𝓝 (atLimit d x)) := .of_forall hl
  have hi := hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm he)
    (.of_forall fun x => le_of_tendsto' (hl x).norm fun n => hc _ (ha n) x)
  refine ⟨hi, le_of_tendsto' (tendsto_integral_of_dominated_convergence _ hm hg
    (fun n => .of_forall (hc _ (ha n))) he) ?_⟩
  intro n
  obtain ⟨_, _, _, _, _, hG, hw, ht', hv, hb, h₀⟩ := h
  have : Nonempty (↥(Finset.univ : Finset (Fin 3))) := ⟨⟨0, Finset.mem_univ _⟩⟩
  exact hG.total_le hd hw ht' hv hb h₀ (cf n) (hc _ (ha n))
    (fun x hx => lower_bound d (ha n) x (total_pos hx))

private theorem on_axis (d : KolmogorovData) {i : Fin 3} {x : State} (hx : x ∈ speciesAxis i) :
    atLimit d x = correctedGrowth d i x := by
  have hp := NNReal.coe_pos.mpr hx.1
  have ht : total x = (x i : ℝ) := by
    unfold total
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    intro j _ hj
    simp [hx.2 j hj]
  rw [atLimit, ht, ite_eq_right hp.ne', weighted, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact mul_div_cancel_left₀ _ hp.ne'
  intro j _ hj
  simp [hx.2 j hj]

/-- An attained limit from the interior with initial total population bounded away from zero
and with no interior mass gives zero mass to the origin under the standing, diffusion, and
type (a) assumptions. -/
public theorem Attained.no_origin (h : Attained d P Finset.univ total ν)
    (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ) (hi : (ν : Measure State) interiorStates = 0) :
    (ν : Measure State) {0} = 0 := by
  obtain ⟨hv, _⟩ := h.law hd
  obtain ⟨hint, hle⟩ := mean_limit hd h
  have haxis (i : Fin 3) : (∫ x, atLimit d x ∂(μ i : Measure State)) = 0 := by
    refine (integral_congr_ae ?_).trans (ha.resident_zero i)
    filter_upwards [(mem_ae_iff_prob_eq_one (measurable_axis i)).mpr (ha.axis_support i)]
      with x hx using on_axis d hx
  have hpos : 0 < atLimit d 0 := by
    simp [atLimit, total, least, ha.origin_positive]
  rw [hv.integral hd hp ha hint, setIntegral_measure_zero _ hi] at hle
  simp only [haxis, mul_zero, Finset.sum_const_zero, add_zero] at hle
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (nonpos_of_mul_nonpos_left hle hpos) measureReal_nonneg)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
