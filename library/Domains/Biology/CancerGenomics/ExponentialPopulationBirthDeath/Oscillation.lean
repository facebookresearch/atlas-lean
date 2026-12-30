/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Grid
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Oscillation of root contributions

Charge the full capacity when a contribution changes at a rational offset
inside a grid interval. Right local constancy detects every change before
the far endpoint this way. Each fixed age eventually incurs no charge as
the mesh tends to zero.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t d : ℝ} {u : PMF ℕ} {χ : ℝ → Noise → ℝ} {ω : Noise}

/-- The constant-in-age contribution charging the capacity at birth. -/
public lemma isToll_capacity (a ν : ℝ) : IsToll a ν (fun _ ↦ capacity a ν) where
  measurable := (measurable_capacity a ν).comp measurable_snd
  nonneg _ _ := zero_le_one.trans (one_le_capacity ..)
  bound _ _ _ := le_rfl

/-- Charge the capacity at age `t` if a rational offset in `[0,d)` changes
the contribution. -/
@[expose] public noncomputable def oscillation (a ν : ℝ) (χ : ℝ → Noise → ℝ)
    (d t : ℝ) (ω : Noise) : ℝ := by
  classical
  exact if ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < d ∧ χ (t + q) ω ≠ χ t ω then capacity a ν ω else 0

/-- The charge for oscillation is admissible whenever the original
contribution is, for any interval length. -/
public theorem IsToll.oscillation_toll (h : IsToll a ν χ) (d : ℝ) :
    IsToll a ν (oscillation a ν χ d) where
  measurable := by
    classical
    refine Measurable.ite (measurableSet_setOfPred.mpr (Measurable.exists fun q ↦ ?_))
      ((measurable_capacity a ν).comp measurable_snd) measurable_const
    refine measurable_const.and (measurable_const.and ?_)
    exact measurableSet_setOfPred.mp (measurableSet_eq_fun
      (h.measurable.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))
      h.measurable).compl
  nonneg _ _ := by
    unfold oscillation
    split
    · exact zero_le_one.trans (one_le_capacity ..)
    · exact le_rfl
  bound _ _ _ := by
    unfold oscillation
    split
    · exact le_rfl
    · exact zero_le_one.trans (one_le_capacity ..)

/-- For an admissible right locally constant contribution on a regular
tree the charge bounds every change at offsets `0 ≤ v < d`. -/
public theorem IsToll.change_le (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (hw : Regular a ν ω) (t : ℝ) {v : ℝ} (hv : 0 ≤ v) (hvd : v < d) :
    |χ (t + v) ω - χ t ω| ≤ oscillation a ν χ d t ω := by
  by_cases he : χ (t + v) ω = χ t ω
  · rw [he, sub_self, abs_zero]
    exact (h.oscillation_toll d).nonneg ..
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hs (t + v) ω hw)
  change t + v < b at hb
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hvd (show v < b - t by linarith))
  have heq : χ (t + q) ω = χ (t + v) ω :=
    hb' (show t + q ∈ Set.Ico (t + v) b from
      ⟨by linarith, by linarith [(lt_min_iff.mp hq').2]⟩)
  rw [oscillation, ite_eq_left ⟨q, hv.trans hq.le, (lt_min_iff.mp hq').1, heq.trans_ne he⟩]
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (h.nonneg ..)).trans (h.bound _ _ hw),
     (sub_le_self _ (h.nonneg ..)).trans (h.bound _ _ hw)⟩

private lemma oscillation_zero (hs : RightStep a ν χ) (hw : Regular a ν ω) (t : ℝ) :
    Tendsto (fun m ↦ oscillation a ν χ (mesh m) t ω) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hs t ω hw)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [mesh_zero.eventually (gt_mem_nhds (sub_pos.mpr hb))] with m hm
  unfold oscillation
  apply ite_eq_right
  rintro ⟨q, hq, hq', he⟩
  exact he (hb' (show t + q ∈ Set.Ico t b from ⟨by linarith, by linarith⟩))

private lemma avg_oscillation_zero (h : IsToll a ν χ) (hs : RightStep a ν χ) (ha : 0 < a)
    (hν : 0 < ν) (hu : u 0 + u 2 = 1) (t : ℝ) :
    Tendsto (fun m ↦ avg u (oscillation a ν χ (mesh m)) t) atTop (𝓝 0) := by
  have he (m : ℕ) := h.oscillation_toll (mesh m)
  have hlim := tendsto_integral_of_dominated_convergence (μ := noiseLaw u)
    (F := fun m ↦ oscillation a ν χ (mesh m) t) (f := fun _ ↦ (0 : ℝ)) (capacity a ν)
    (fun m ↦ ((he m).memLp ha hν hu t).aestronglyMeasurable)
    ((capacity_bound ha hν u).2.integrable one_le_two)
    (fun m ↦ (ae_regular ha hν hu).mono fun ω hw ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((he m).nonneg ..)]
      exact (he m).bound _ _ hw)
    ((ae_regular ha hν hu).mono fun _ hw ↦ oscillation_zero hs hw t)
  simpa only [integral_zero, avg] using hlim

/-- For positive rates and supercritical binary offspring, the coefficient
of the oscillation charge tends to zero along the reciprocal integer grids
for every admissible right locally constant contribution. -/
public theorem IsToll.coefficient_oscillation (h : IsToll a ν χ) (hs : RightStep a ν χ)
    (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    Tendsto (fun m ↦ coefficient a u (oscillation a ν χ (mesh m))) atTop (𝓝 0) := by
  let B := ∫ ω, capacity a ν ω ∂noiseLaw u
  let r := growthRate a u
  let g (m : ℕ) := avg u (oscillation a ν χ (mesh m))
  have hm (m : ℕ) : Measurable (g m) := measurable_avg u (h.oscillation_toll _).measurable
  have hi : IntegrableOn (fun x ↦ exp (-(r * x)) * B) (Set.Ioi 0) := by
    simp_rw [← neg_mul]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const _
  have ht : Tendsto (fun m ↦ ∫ x in Set.Ioi 0, exp (-(r * x)) * g m x) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun m x ↦ exp (-(r * x)) * g m x) (f := fun _ ↦ (0 : ℝ))
      _ (fun m ↦ Measurable.aestronglyMeasurable (Measurable.mul (by fun_prop) (hm m))) hi
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          ((h.oscillation_toll _).avg_bound ha hν hu x) (exp_pos _).le)
      (Eventually.of_forall fun x ↦ by
        simpa only [mul_zero, g] using
          (avg_oscillation_zero h hs ha hν hu x).const_mul (exp (-(r * x))))
    simpa only [integral_zero, avg] using hlim
  simpa only [mul_zero, coefficient, g, r] using ht.const_mul (a + r)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
