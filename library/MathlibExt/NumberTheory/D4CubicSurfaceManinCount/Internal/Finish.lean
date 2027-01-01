/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Density

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
open MeasureTheory

open Smooth Average in
private theorem local_limit : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : Space, Tendsto (fun B => localCount B x)
    atTop (nhds (chamber.indicator (fun _ => C) x)) := by
  choose c hc hlim using bulk_limit
  let y : Space := fun _ => 1/12
  have hy : y ∈ chamber := by norm_num [y,chamber,lastExp,qExp]
  have hm : Monotone c := by
    intro i j h
    exact le_of_tendsto_of_tendsto (hlim i y hy) (hlim j y hy)
      ((eventually_gt_atTop (1:ℝ)).mono (fun _ hb => bulk_mono (Nat.add_le_add_right h 20) hb))
  have hu : BddAbove (Set.range c) := by
    refine ⟨110592000000 * (1/(rho-1) + 0),?_⟩
    rintro _ ⟨n,rfl⟩
    have hh := ((loss_small (positive_alpha hy.1)).const_add (1/(rho-1))).const_mul 110592000000
    apply le_of_tendsto_of_tendsto (hlim n y hy) hh
    filter_upwards [eventually_ge_atTop (12288:ℝ),Real.tendsto_log_atTop.eventually
        (eventually_ge_atTop 1)] with B hb hl
    exact (bulk_sandwich hb hl _ y).1.trans (simple_bound hb hl y)
  refine ⟨⨆ n, c n, (hc 0).trans_le (le_ciSup hu 0),?_⟩
  filter_upwards [ae_generic] with x hg
  by_cases hx : x ∈ chamber
  · rw [Set.indicator_of_mem hx]
    exact from_bulk (positive_alpha hx.1) c _ (tendsto_atTop_ciSup hm hu) (fun n => hlim n x hx)
  · rw [Set.indicator_of_notMem hx]
    by_cases h : ∀ i, 0 < x i
    · exact from_bulk (positive_alpha h) (fun _ => 0) _ tendsto_const_nhds
        (fun n => tendsto_const_nhds.congr' ((bulk_outside hg hx (n+20)).mono fun _ he => he.symm))
    · push Not at h
      obtain ⟨i,hi⟩ := h
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (6:ℝ)] with B hb
      have he : cluster B x = ∅ := eq_empty_of_forall_notMem fun s hs =>
        hg.1 i (le_antisymm hi (cluster_support hb hs i).1)
      simp [count_cluster,he]

open Smooth Average in
private theorem local_bound :
    ∃ K : ℝ, ∀ᶠ B in atTop, ∀ᵐ x : Space, ‖localCount B x‖ ≤ K * guard6 x := by
  let K : ℝ := 110592000000 * (27/(rho-1) + logConst * 3072)
  have hl : 0 < logConst := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold logConst; positivity
  have hr := sub_pos.mpr rho_one
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (12288:ℝ), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with B hb he
  have hB : 0 < B := by linarith
  have hae : (Set.univ.pi (fun _ : Fin 6 => Set.Ioo (0:ℝ) 3)) =ᵐ[volume]
      Set.Icc (0:Space) (fun _ => 3) := Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [hae] with x hx
  have hnn : 0 ≤ localCount B x := by
    rw [count_cluster]; unfold mass; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  rcases (cluster B x).eq_empty_or_nonempty with h|⟨s,h⟩
  · rw [count_cluster,h,sum_empty,zero_div]
    exact mul_nonneg hk.le (guard_nonneg x)
  · have hs := cluster_support (by linarith) h
    have hx' : x ∈ Set.Icc (0:Space) (fun _ => 3) :=
      ⟨fun i => (hs i).1,fun i => (hs i).2.trans (by norm_num)⟩
    have hi : inside x := fun i => (show x ∈ Set.univ.pi (fun _ : Fin 6 => Set.Ioo (0:ℝ) 3) by
      exact hx.mpr hx') i (Set.mem_univ i)
    rw [guard_repr hi,← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr (prod_pos fun i _ => (hi
        i).1))]
    obtain ⟨h1,h2⟩ := guard_est hi he
    have ha : 0 < growth B x := Real.exp_pos _
    have h3 := (div_le_iff₀ ha).mpr h2
    apply (mul_le_mul_of_nonneg_right (simple_bound hb he x) (Real.sqrt_nonneg _)).trans
    unfold K
    rw [mul_assoc,add_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · rw [div_mul_eq_mul_div,one_mul]; exact div_le_div_of_nonneg_right h1 hr.le
    · rw [div_mul_eq_mul_div,mul_assoc,mul_comm ((4*Real.log B)^2),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h3 hl.le

private theorem patch_estimate : ∃ C : ℝ, 0 < C ∧ Tendsto
    (fun B : ℝ => sumCount B / (B * Real.log B ^ 6)) atTop (nhds C) := by
  obtain ⟨C,hC,hl⟩ := local_limit
  obtain ⟨K,hK⟩ := local_bound
  have h := tendsto_integral_filter_of_dominated_convergence (F := localCount)
    (f := chamber.indicator (fun _ => C)) _
    (Eventually.of_forall (fun B => (local_integrable B).aestronglyMeasurable)) hK
    (guard_integrable.const_mul K) hl
  rw [integral_indicator_const _ chamber_open.measurableSet,smul_eq_mul] at h
  have ht := pow_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) 6
  refine ⟨_, div_pos (mul_pos chamber_pos hC) ht, (h.div_const _).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  rw [local_integral hB,mul_div_cancel_left₀ _ ht.ne']

theorem lattice_estimate : ∃ C : ℝ, 0 < C ∧ Tendsto
    (fun B : ℝ => ((lattice B).ncard : ℝ) / (B * Real.log B ^ 6)) atTop (nhds C) := by
  simpa only [count_as_sum, Nat.cast_sum, sumCount] using patch_estimate

end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
