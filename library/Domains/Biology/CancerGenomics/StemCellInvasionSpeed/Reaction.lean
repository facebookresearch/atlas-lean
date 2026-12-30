/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StemCellSlowManifold
public import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Crossing
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Lipschitz reaction on the full line

Compare two total densities using the slow-manifold identity. This bounds the difference
of the reaction values even when the graph has a vertical tangent at the origin.
-/

open Set Filter Topology
open scoped NNReal
open Domains.Biology.CancerGenomics.StemCellSlowManifold

namespace Domains.Biology.CancerGenomics.StemCellInvasionSpeed

noncomputable section

/-- Positive diffusion and a globally Lipschitz reaction vanishing outside the open unit
interval. The reaction is positive there and satisfies `f x ≤ r x` for `x ≥ 0`, where `r`
is its positive right slope at zero. The positive number `k` satisfies `d k² = r`. -/
public structure Law where
  d : ℝ
  r : ℝ
  k : ℝ
  L : ℝ≥0
  f : ℝ → ℝ
  hd : 0 < d
  hr : 0 < r
  hk : 0 < k
  scale : d * k ^ 2 = r
  lip : LipschitzWith L f
  left : ∀ x, x ≤ 0 → f x = 0
  right : ∀ x, 1 ≤ x → f x = 0
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x
  upper : ∀ x, 0 ≤ x → f x ≤ r * x
  slope : Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 r)

namespace Law

variable (P : Law)

/-- The speed selected by the linear reaction at zero. -/
@[expose] public def speed := 2 * P.d * P.k

/-- The linear speed is positive. -/
public theorem speed_pos : 0 < P.speed := mul_pos (mul_pos (by norm_num) P.hd) P.hk

/-- The extended reaction is nonnegative everywhere. -/
public theorem nonneg (x : ℝ) : 0 ≤ P.f x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (P.left x hx).ge
  rcases lt_or_ge x 1 with hy | hy
  · exact (P.pos x ⟨hx, hy⟩).le
  · exact (P.right x hy).ge

/-- The extended reaction is bounded above by its right slope at zero. -/
public theorem le_rate (x : ℝ) : P.f x ≤ P.r := by
  rcases le_or_gt x 0 with hx | hx
  · rw [P.left x hx]; exact P.hr.le
  rcases lt_or_ge x 1 with hy | hy
  · exact (P.upper x hx.le).trans (mul_le_of_le_one_right P.hr.le hy.le)
  · rw [P.right x hy]; exact P.hr.le

/-- The difference of any two reaction values is a bounded coefficient times the difference
of the arguments, including when the arguments agree. -/
public theorem secant (x y : ℝ) : ∃ b : ℝ, |b| ≤ P.L ∧ P.f x - P.f y = b * (x - y) := by
  by_cases h : x = y
  · subst y; exact ⟨0, by simp, by simp⟩
  refine ⟨(P.f x - P.f y) / (x - y), ?_, (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
  simpa only [Real.dist_eq] using P.lip.dist_le_mul x y

end Law

variable (F : VolumeLimitation) {α d : ℝ}

private theorem difference_bound (hα : 0 < α) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    |reaction F α y - reaction F α x| ≤ (α + 1) * (y - x) := by
  let n (z : ℝ) := z + slowManifoldGraph F α z
  obtain ⟨ex, vx, ix, _⟩ := slowManifoldGraph_mem F hα hx
  obtain ⟨ey, vy, iy, _⟩ := slowManifoldGraph_mem F hα hy
  change α * slowManifoldGraph F α x = F (n x) * n x at ex
  change α * slowManifoldGraph F α y = F (n y) * n y at ey
  have nx : x ≤ n x := le_add_of_nonneg_right vx
  have ny : y ≤ n y := le_add_of_nonneg_right vy
  have hnx : n x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans nx, ix.2⟩
  have hny : n y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.trans ny, iy.2⟩
  have nxy : n x ≤ n y := (totalDensity_strictMonoOn F hα).1.monotoneOn hx hy hxy
  obtain ⟨_, hm, ha⟩ := F.continuousOn_mapsTo_strictAntiOn
  have fxy : F (n y) ≤ F (n x) := ha.antitoneOn hnx hny nxy
  have fy : F (n y) ∈ Icc (0 : ℝ) 1 := hm hny.1
  have fyα : F (n y) ≤ α := by
    have hv : 0 ≤ vStar F α := by
      rcases lt_or_ge α 1 with h | h
      · exact ((vStar_spec F hα).1 h).1.1.le
      · rw [(vStar_spec F hα).2.1 h]
    exact (ha.antitoneOn ⟨hv, iy.1.trans iy.2⟩ hny iy.1).trans
      ((vStar_spec F hα).2.2.trans_le (min_le_left _ _))
  have hx' : n x * (α - F (n x)) = α * x := by
    rw [mul_sub, mul_comm (n x) (F _), ← ex]
    unfold n
    ring
  have hy' : n y * (α - F (n y)) = α * y := by
    rw [mul_sub, mul_comm (n y) (F _), ← ey]
    unfold n
    ring
  change |F (n y) * y - F (n x) * x| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [hx', hy', hxy, mul_nonneg (sub_nonneg.mpr nxy) (sub_nonneg.mpr fyα),
      mul_le_mul_of_nonneg_right nx (sub_nonneg.mpr fxy), mul_nonneg fy.1 (sub_nonneg.mpr hxy)]
  · linarith only [mul_le_mul_of_nonneg_right fxy hx.1,
      mul_le_mul_of_nonneg_right fy.2 (sub_nonneg.mpr hxy), mul_nonneg hα.le (sub_nonneg.mpr hxy)]

private theorem reaction_lip (hα : 0 < α) :
    LipschitzOnWith (α + 1).toNNReal (reaction F α) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact difference_bound F hα hx hy h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact difference_bound F hα hy hx h

/-- For positive `α` and continuous `F` on the unit interval, the clamped reaction has the
right slope from `reaction_fisherKPP`: near zero on the right the projection is the identity. -/
private theorem slope_limit (hF : ContinuousOn F (Icc 0 1)) (hα : 0 < α) :
    Tendsto (fun x => reaction F α (projIcc 0 1 zero_le_one x) / x) (𝓝[>] 0)
      (𝓝 (F (vStar F α))) := by
  let n (x : ℝ) := x + slowManifoldGraph F α x
  have hmap : MapsTo n (Icc 0 1) (Icc 0 1) := by
    intro x hx
    obtain ⟨_, hv, hn, _⟩ := slowManifoldGraph_mem F hα hx
    exact ⟨add_nonneg hx.1 hv, hn.2⟩
  have hc : ContinuousOn n (Icc 0 1) :=
    continuousOn_id.add (slowManifoldGraph_endpoints F hα).2.2.2.1
  have hI : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Icc 0 1 ∧ x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hy
    exact ⟨⟨le_of_lt hx, hy⟩, ne_of_gt hx⟩
  have ht := (hF.comp hc hmap 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_of_mem (t := Ioi 0) (hI.mono fun _ h => h.1))
  rw [show vStar F α = n 0 from (totalDensity_strictMonoOn F hα).2.1.symm]
  apply ht.congr'
  filter_upwards [hI] with x hx
  rw [projIcc_of_mem _ hx.1]
  exact (mul_div_cancel_right₀ _ hx.2).symm

/-- For `F` continuous on `[0,1]` and positive `α` and `d`, the reduced reaction extends
to a `Law` with diffusion `d`, right slope `F (vStar F α)` and speed `invasionSpeed d α`. -/
public theorem exists_law (hF : ContinuousOn F (Icc 0 1)) (hα : 0 < α) (hd : 0 < d) :
    ∃ P : Law, P.d = d ∧ P.r = F (vStar F α) ∧ P.speed = invasionSpeed d α ∧
      EqOn P.f (reaction F α) (Icc 0 1) := by
  let r := F (vStar F α)
  obtain ⟨h0, h1, hp, _, hr, _⟩ := reaction_fisherKPP F hα
  let k := Real.sqrt (d * r) / d
  have hr' : 0 < r := hr
  have hk : 0 < k := by unfold k; positivity
  have scale : d * k ^ 2 = r := by
    unfold k
    rw [div_pow, Real.sq_sqrt (mul_pos hd hr').le]
    field_simp
  let f : ℝ → ℝ := fun x => reaction F α (projIcc 0 1 zero_le_one x)
  have eq : EqOn f (reaction F α) (Icc 0 1) := fun x hx => by simp [f, projIcc_of_mem _ hx]
  have lip : LipschitzWith (α + 1).toNNReal f := by
    have h := (lipschitzOnWith_iff_restrict.mp (reaction_lip F hα)).comp
      (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one))
    rw [mul_one] at h
    exact h
  have left (x : ℝ) (hx : x ≤ 0) : f x = 0 := by
    unfold f
    rw [projIcc_of_le_left _ hx]
    exact h0
  have right (x : ℝ) (hx : 1 ≤ x) : f x = 0 := by
    unfold f
    rw [projIcc_of_right_le _ hx]
    exact h1
  have upper (x : ℝ) (hx : 0 ≤ x) : f x ≤ r * x := by
    rcases le_total x 1 with h | h
    · rw [eq ⟨hx, h⟩]; exact reaction_le_mul F hα ⟨hx, h⟩
    · rw [right x h]; positivity
  let P : Law := ⟨d, r, k, _, f, hd, hr, hk, scale, lip, left, right,
    fun x hx => (eq (Ioo_subset_Icc_self hx)).symm ▸ hp x hx, upper, slope_limit F hF hα⟩
  refine ⟨P, rfl, rfl, ?_, eq⟩
  rw [(invasionSpeed_eq F hd hα).1]
  change 2 * d * (Real.sqrt (d * r) / d) = 2 * Real.sqrt (d * r)
  field_simp

end

end Domains.Biology.CancerGenomics.StemCellInvasionSpeed
