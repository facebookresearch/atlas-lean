/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.ProfileLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the centered waves

For two centered profiles of the same law and positive speed, use height as the independent
variable. The squared difference of the two squared phase slopes is nondecreasing with
height and tends to zero at the upper equilibrium. Thus the initial phase points agree.
For the converse speed bound, negative speeds are ruled out
by an integrating factor and nonnegative speeds by the linear spreading bound.
-/

open Set Filter Topology
open Domains.Biology.CancerGenomics.StemCellSlowManifold

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

variable {P : Law} {c x : ℝ} {U V : Shot P c}

namespace Profile

private def inv (U : Shot P c) := Function.invFun U.u

private theorem inv_eq (h : Profile U) (hx : x ∈ Ioo (0 : ℝ) 1) : U.u (inv U x) = x := by
  obtain ⟨a, ha⟩ := (h.right.eventually_lt_const hx.1).exists
  obtain ⟨b, hb⟩ := (h.left.eventually_const_lt hx.2).exists
  exact Function.invFun_eq (intermediate_value_univ a b (f := U.u) U.continuous.fst ⟨ha.le, hb.le⟩)

private theorem inv_cont (h : Profile U) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (inv U) x := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hl : x < U.u a := (h.inv_eq hx).symm.trans_lt (h.strictAnti ha)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, Iio_mem_nhds hl] with y hy hy'
    exact h.strictAnti.lt_iff_gt.mp ((h.inv_eq hy).trans_lt hy')
  · intro b hb
    have hl : U.u b < x := (h.strictAnti hb).trans_eq (h.inv_eq hx)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, Ioi_mem_nhds hl] with y hy hy'
    exact h.strictAnti.lt_iff_gt.mp (lt_of_lt_of_eq hy' (h.inv_eq hy).symm)

private def phase (U : Shot P c) (x : ℝ) := U.p (inv U x)

private theorem phase_deriv (h : Profile U) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => phase U y ^ 2) (2 * (c * phase U x - P.f x) / P.d) x := by
  have hp := h.pos (inv U x)
  have he : ∀ᶠ y in 𝓝 x, U.u (inv U y) = y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h.inv_eq hy
  have hi := HasDerivAt.of_local_left_inverse (h.inv_cont hx) (U.du _) (neg_ne_zero.mpr hp.ne') he
  have hs := (U.dp (inv U x)).comp x hi
  rw [h.inv_eq hx] at hs
  simp only [sq]
  have hs' : HasDerivAt (phase U) ((P.f x - c * U.p (inv U x)) / P.d *
      (-U.p (inv U x))⁻¹) x := hs
  have hd := P.hd
  convert hs'.fun_mul hs' using 1
  unfold phase
  field_simp
  ring

private theorem phase_limit (h : Profile U) : Tendsto (phase U) (𝓝[<] 1) (𝓝 0) := by
  apply h.flat.comp (f := inv U)
  apply tendsto_atBot.mpr
  intro t
  filter_upwards [Ioo_mem_nhdsLT (h.range t).2] with x hx
  have hu : x ∈ Ioo (0 : ℝ) 1 := ⟨(h.range t).1.trans hx.1, hx.2⟩
  exact (h.strictAnti.lt_iff_gt.mp (hx.1.trans_eq (h.inv_eq hu).symm)).le

private theorem phase_compare (hc : 0 < c) (h : Profile U) (g : Profile V) :
    MonotoneOn (fun y => (phase U y ^ 2 - phase V y ^ 2) ^ 2) (Ioo (0 : ℝ) 1) := by
  let G (y : ℝ) := (phase U y ^ 2 - phase V y ^ 2) ^ 2
  have dG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt G
      (4 * c * (phase U x + phase V x) * (phase U x - phase V x) ^ 2 / P.d) x := by
    have hd := (h.phase_deriv hx).fun_sub (g.phase_deriv hx)
    unfold G
    simp only [pow_two] at hd ⊢
    convert hd.fun_mul hd using 1
    have hd' := P.hd
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun x hx => (dG x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dG x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(dG x (interior_subset hx)).deriv]
  have hu : 0 < phase U x := h.pos _
  have hv : 0 < phase V x := g.pos _
  have := P.hd
  positivity

/-- Two centered profiles for the same law and the same positive speed agree everywhere. -/
public theorem unique (hc : 0 < c) (h : Profile U) (g : Profile V) : U.u = V.u := by
  have hm := phase_compare hc h g
  have ht : Tendsto (fun y => (phase U y ^ 2 - phase V y ^ 2) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((h.phase_limit.pow 2).sub (g.phase_limit.pow 2)).pow 2
  have he : (phase U (1 / 2) ^ 2 - phase V (1 / 2) ^ 2) ^ 2 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) / 2 < 1 by norm_num)] with y hy
    exact hm ⟨by norm_num, by norm_num⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1.le
  have hh : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hu : inv U (1 / 2) = 0 := h.strictAnti.injective ((h.inv_eq hh).trans h.center.symm)
  have hv : inv V (1 / 2) = 0 := g.strictAnti.injective ((g.inv_eq hh).trans g.center.symm)
  unfold phase at he
  rw [hu, hv] at he
  have hp : U.p 0 = V.p 0 := (sq_eq_sq₀ (h.pos 0).le (g.pos 0).le).mp
    (sub_eq_zero.mp (by nlinarith))
  have hs := Shot.unique (h.center.trans g.center.symm) hp
  exact funext fun z => congrArg Prod.fst (congrFun hs z)

variable {F : VolumeLimitation} {α : ℝ}

/-- If the law agrees with the reduced reaction on the unit interval, a centered profile
gives a travelling front for that reaction at the same speed and diffusion. -/
public theorem travelling (h : Profile U) (he : EqOn P.f (reaction F α) (Icc 0 1)) :
    IsTravellingFront F α P.d c U.u := by
  have du : deriv U.u = -U.p := funext fun z => (U.du z).deriv
  have dp : deriv U.p = fun z => (P.f (U.u z) - c * U.p z) / P.d :=
    funext fun z => (U.dp z).deriv
  have hu : Continuous U.u := U.continuous.fst
  have hp : Continuous U.p := U.continuous.snd
  have hp' : ContDiff ℝ 1 U.p := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (U.dp t).differentiableAt, ?_⟩
    rw [dp]
    exact ((P.lip.continuous.comp hu).sub (continuous_const.mul hp)).div_const _
  refine ⟨?_, ?_, h.range, h.left, h.right⟩
  · refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun z => (U.du z).differentiableAt, by simp, ?_⟩
    rw [du]
    exact hp'.neg
  · intro z
    rw [du, deriv.neg, dp, Pi.neg_apply, ← he (Ioo_subset_Icc_self (h.range z))]
    have hd := P.hd
    field_simp
    ring

end Profile

private theorem speed_pos_of_front (P : Law) {F : VolumeLimitation} {α : ℝ}
    (he : EqOn P.f (reaction F α) (Icc 0 1)) {φ : ℝ → ℝ}
    (h : IsTravellingFront F α P.d c φ) : 0 < c := by
  obtain ⟨hφ, hode, hrange, _, ht⟩ := h
  have hd := P.hd
  have dφ (x : ℝ) := (hφ.differentiable (by norm_num) x).hasDerivAt
  let U : Shot P c := {
    u := φ
    p := fun z => -deriv φ z
    du := fun z => by simpa using dφ z
    dp := fun z => by
      convert (hφ.differentiable_deriv_two z).hasDerivAt.neg using 1
      rw [he (Ioo_subset_Icc_self (hrange z))]
      field_simp
      linarith [hode z] }
  obtain ⟨z, hz, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (hrange 0).1)).exists
  obtain ⟨a, _, ha⟩ := exists_deriv_eq_slope φ hz hφ.continuous.continuousOn
    (hφ.differentiable (by norm_num)).differentiableOn
  have hp : 0 < U.p a := neg_pos.mpr (ha.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hz)))
  by_contra! hn
  refine no_positive_growth (a := a) (b := 0) (f := fun z => -φ z) (g := U.p) hp
    (fun z => by exact (dφ z).neg) (fun z _ => neg_nonpos.mpr (hrange z).1.le) ?_
  intro t hat
  have hw := U.weighted_p hat
  have hle := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hat (div_nonpos_of_nonpos_of_nonneg hn hd.le))
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hle hp.le).trans hw) (Real.exp_pos _)

/-- With positive diffusion and positive death rate, the speeds of reduced travelling
fronts are precisely those at least `invasionSpeed d α`. -/
public theorem front_speeds (F : VolumeLimitation) {α d : ℝ} (hα : 0 < α) (hd : 0 < d)
    (c : ℝ) : (∃ φ : ℝ → ℝ, IsTravellingFront F α d c φ) ↔ invasionSpeed d α ≤ c := by
  obtain ⟨P, rfl, _, hs, he⟩ := exists_law F F.differentiableOn.continuousOn hα hd
  constructor
  · rintro ⟨φ, h⟩
    exact (not_isTravellingFront_of_sq_lt F hα hd).2 (speed_pos_of_front P he h).le h
  · intro h
    obtain ⟨V, hV, _⟩ := above_profiles P (hs.trans_le h)
    exact ⟨V.u, hV.travelling he⟩

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
