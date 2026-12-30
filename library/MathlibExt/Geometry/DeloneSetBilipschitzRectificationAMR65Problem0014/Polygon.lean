/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Curve
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Cutting the closed unit disk along a chord

The open arc on either side of the chord contains a connected subset approaching both
endpoints. This ensures that both sides lose a mark when cutting along a polygon diagonal.
-/

open Set Function Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace MathlibExt.Geometry.PlanarFilling

private def disk := closedBall (0 : ℂ) 1
private def rim := sphere (0 : ℂ) 1
private noncomputable def h (a b x : ℂ) : ℝ := ((x - a) / (b - a)).im
private def cap (a b : ℂ) := disk ∩ {x | 0 ≤ h a b x}
private def arc (a b : ℂ) := rim ∩ {x | 0 ≤ h a b x}

variable {a b : ℂ}

private theorem h_cont (a b) : Continuous (h a b) := by unfold h; fun_prop

private theorem h_open (hab : a ≠ b) : IsOpenMap (h a b) := by
  let e := Homeomorph.mulRight₀ (b - a)⁻¹ (inv_ne_zero (sub_ne_zero.mpr hab.symm))
  change IsOpenMap (fun x ↦ ((x - a) / (b - a)).im)
  simp only [div_eq_mul_inv]
  exact isOpenMap_im.comp (e.isOpenMap.comp (isOpenMap_sub_right a))

private theorem h_flip (hab : a ≠ b) (x : ℂ) : h b a x = -h a b x := by
  have e : (x - b) / (a - b) = 1 - (x - a) / (b - a) := by
    rw [← neg_sub b a, div_neg]
    have := sub_ne_zero.mpr hab.symm
    field_simp; ring
  simp [h, e]

private theorem h_line (hab : a ≠ b) (t : ℝ) : h a b ((1 - t) • a + t • b) = 0 := by
  have e : ((1 - t) • a + t • b - a) / (b - a) = (t : ℂ) := by
    rw [div_eq_iff (sub_ne_zero.mpr hab.symm)]
    simp only [Complex.real_smul, ofReal_sub, ofReal_one]; ring
  rw [h, e, ofReal_im]

private theorem h_zero (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b)
    {x : ℂ} (hx : x ∈ disk) : h a b x = 0 ↔ x ∈ segment ℝ a b := by
  rw [segment_eq_image]
  constructor
  · intro he
    let t := ((x - a) / (b - a)).re
    have ht : (t : ℂ) = (x - a) / (b - a) :=
      Complex.ext (by simp [t]) (by rw [ofReal_im]; exact he.symm)
    have eq : (1 - t) • a + t • b = x := by
      have hk := (div_eq_iff (sub_ne_zero.mpr hab.symm)).mp ht.symm
      simp only [Complex.real_smul, ofReal_sub, ofReal_one]
      linear_combination -hk
    have hn : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
    have hn' : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
    have hsq : ‖x‖ ^ 2 = 1 - t * (1 - t) * ‖b - a‖ ^ 2 := by
      rw [← eq, Complex.sq_norm, Complex.sq_norm]
      have h₁ : normSq a = 1 := by rw [← Complex.sq_norm, hn, one_pow]
      have h₂ : normSq b = 1 := by rw [← Complex.sq_norm, hn', one_pow]
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, smul_re, smul_im,
        smul_eq_mul] at h₁ h₂ ⊢
      linear_combination (1 - t) * h₁ + t * h₂
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hp : 0 < ‖b - a‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) _
    have hle : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_left
      (by nlinarith [norm_nonneg x] : 0 ≤ t * (1 - t) * ‖b - a‖ ^ 2) hp
    exact ⟨t, ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1)]⟩, eq⟩
  · rintro ⟨t, _, rfl⟩; exact h_line hab t

private theorem rim_zero (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b)
    {x : ℂ} (hx : x ∈ rim) (he : h a b x = 0) : x = a ∨ x = b := by
  by_contra! hn
  have ho := mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm
    ((h_zero ha hb hab (sphere_subset_closedBall hx)).mp he)
  have hh := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
    (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) hab ho
  rw [interior_closedBall _ one_ne_zero, mem_ball] at hh
  exact hh.ne hx

private theorem half_convex (a b : ℂ) : Convex ℝ {x | 0 ≤ h a b x} := by
  intro x hx y hy u v hu hv huv
  have eq : (u • x + v • y - a) / (b - a) =
      u • ((x - a) / (b - a)) + v • ((y - a) / (b - a)) := by
    simp only [Complex.real_smul, div_eq_mul_inv]
    have hc : (u : ℂ) + v = 1 := by exact_mod_cast huv
    linear_combination a * (b - a)⁻¹ * hc
  change 0 ≤ h a b (u • x + v • y)
  rw [h, eq, add_im, smul_im, smul_im, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

private theorem cap_inside (hab : a ≠ b) :
    interior (cap a b) = ball 0 1 ∩ {x | 0 < h a b x} := by
  have hh := (h_open hab).preimage_interior_eq_interior_preimage (h_cont a b) (Ici 0)
  rw [interior_Ici] at hh
  rw [cap, disk, interior_inter, interior_closedBall _ one_ne_zero]
  exact congrArg (ball (0 : ℂ) 1 ∩ ·) hh.symm

private theorem positive (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    ∃ x ∈ ball (0 : ℂ) 1, 0 < h a b x := by
  let m := (1 - (1/2 : ℝ)) • a + (1/2 : ℝ) • b
  have hm : m ∈ openSegment ℝ a b := by
    rw [openSegment_eq_image]; exact ⟨1/2, by constructor <;> norm_num, rfl⟩
  have hi := (strictConvex_closedBall ℝ _ _).openSegment_subset (sphere_subset_closedBall ha)
    (sphere_subset_closedBall hb) hab hm
  rw [interior_closedBall _ one_ne_zero] at hi
  have hn := (h_open hab).image_mem_nhds (isOpen_ball.mem_nhds hi)
  rw [show h a b m = 0 from h_line hab _] at hn
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  obtain ⟨x, hx, he⟩ := hsub (show t ∈ ball (0 : ℝ) r by simpa [abs_of_pos ht])
  exact ⟨x, hx, he ▸ ht⟩

private theorem cap_body (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) : Body (cap a b) := by
  obtain ⟨x, hx, hx'⟩ := positive ha hb hab
  exact ⟨(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (h_cont _ _)),
    (convex_closedBall ..).inter (half_convex _ _), by rw [cap_inside hab]; exact ⟨x, hx, hx'⟩⟩

private theorem cap_rim (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    frontier (cap a b) = arc a b ∪ segment ℝ a b := by
  rw [(cap_body ha hb hab).comp.isClosed.frontier_eq, cap_inside hab]
  ext x
  constructor
  · rintro ⟨⟨hx, hx'⟩, hn⟩
    rcases (show 0 ≤ h a b x from hx').eq_or_lt with he | he
    · exact Or.inr ((h_zero ha hb hab hx).mp he.symm)
    · exact Or.inl ⟨le_antisymm (mem_closedBall.mp hx) (not_lt.mp fun h ↦ hn ⟨h, he⟩), he.le⟩
  · rintro (⟨hx, hx'⟩ | hx)
    · exact ⟨⟨sphere_subset_closedBall hx, hx'⟩, fun h ↦ (mem_ball.mp h.1).ne hx⟩
    · have hd : x ∈ disk := (convex_closedBall ..).segment_subset
        (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) hx
      have he := (h_zero ha hb hab hd).mpr hx
      exact ⟨⟨hd, he.ge⟩, fun hn ↦ (show 0 < h a b x from hn.2).ne he.symm⟩

private theorem rim_positive (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    ∃ x ∈ rim, 0 < h a b x := by
  obtain ⟨x, hx, he⟩ := positive ha hb hab
  obtain ⟨p, hp, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨x, ball_subset_closedBall hx⟩ (h_cont a b).continuousOn
  refine ⟨p, ?_, he.trans_le (hm (ball_subset_closedBall hx))⟩
  by_contra hn
  have hl : dist p 0 < 1 := (mem_closedBall.mp hp).lt_of_ne hn
  have hnb := (h_open hab).image_mem_nhds (isOpen_ball.mem_nhds (mem_ball.mpr hl))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  obtain ⟨y, hy, heq⟩ := hsub (show h a b p + t ∈ ball (h a b p) r by
    simpa [Real.dist_eq, abs_of_pos ht])
  have hy' : h a b y ≤ h a b p := hm (ball_subset_closedBall hy)
  exact (lt_add_of_pos_right (h a b p) ht).not_ge (heq ▸ hy')

private theorem open_arc (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    ∃ s ⊆ rim, IsPreconnected s ∧ (∀ x ∈ s, 0 < h a b x) ∧ a ∈ closure s ∧ b ∈ closure s := by
  let γ := circleMap (0 : ℂ) 1
  have hc : Continuous γ := continuous_circleMap _ _
  have hm (t) : γ t ∈ rim := circleMap_mem_sphere _ zero_le_one _
  have hfull : range γ = rim := by simp [γ, rim, range_circleMap]
  obtain ⟨l, hl⟩ := hfull.symm.subset ha
  let r := l + 2 * π
  have hr : γ r = a := (periodic_circleMap 0 1 l).trans hl
  have hsur : γ '' Icc l r = rim :=
    ((periodic_circleMap 0 1).image_Icc Real.two_pi_pos l).trans hfull
  obtain ⟨u, hu, eu⟩ := hsur.symm.subset hb
  have hlu : l < u := hu.1.lt_of_ne (fun he ↦ hab (hl.symm.trans ((congrArg γ he).trans eu)))
  have hur : u < r := hu.2.lt_of_ne (fun he ↦ hab (hr.symm.trans ((congrArg γ he.symm).trans eu)))
  obtain ⟨p, hp, hpos⟩ := rim_positive ha hb hab
  have ha₀ : h a b a = 0 := by simp [h]
  have hb₀ : h a b b = 0 := by simp [h, sub_ne_zero.mpr hab.symm]
  obtain ⟨t, ht, et⟩ := hsur.symm.subset hp
  have hpa : p ≠ a := fun he ↦ hpos.ne' (he.symm ▸ ha₀)
  have hpb : p ≠ b := fun he ↦ hpos.ne' (he.symm ▸ hb₀)
  have hlt : l < t := ht.1.lt_of_ne (fun he ↦ hpa (et.symm.trans ((congrArg γ he.symm).trans hl)))
  have htr : t < r := ht.2.lt_of_ne (fun he ↦ hpa (et.symm.trans ((congrArg γ he).trans hr)))
  have htu : t ≠ u := fun he ↦ hpb (et.symm.trans ((congrArg γ he).trans eu))
  have aux (v w : ℝ) (hv : l ≤ v) (hw : w ≤ r) (hv' : u ≤ v ∨ w ≤ u)
      (ht' : t ∈ Ioo v w) : IsPreconnected (γ '' Ioo v w) ∧
      (∀ x ∈ γ '' Ioo v w, 0 < h a b x) ∧ γ v ∈ closure (γ '' Ioo v w) ∧
      γ w ∈ closure (γ '' Ioo v w) := by
    have hne := ht'.1.trans ht'.2
    have hs : IsPreconnected (γ '' Ioo v w) := isPreconnected_Ioo.image γ hc.continuousOn
    have hcl : γ '' Icc v w ⊆ closure (γ '' Ioo v w) := by
      rw [← closure_Ioo hne.ne]; exact image_closure_subset_closure_image hc
    refine ⟨hs, ?_, hcl ⟨v, left_mem_Icc.mpr hne.le, rfl⟩, hcl ⟨w, right_mem_Icc.mpr hne.le, rfl⟩⟩
    intro x hx
    by_contra! hn
    obtain ⟨_, ⟨s, hs', rfl⟩, he⟩ := hs.intermediate_value hx ⟨t, ht', et⟩
      (h_cont a b).continuousOn (show 0 ∈ Icc (h a b x) (h a b p) from ⟨hn, hpos.le⟩)
    have hls := hv.trans_lt hs'.1
    have hsr := hs'.2.trans_le hw
    unfold r at hsr hur
    rcases rim_zero ha hb hab (hm s) he with he' | he'
    · exact hls.ne (eq_of_circleMap_eq one_ne_zero (by rw [abs_lt]; constructor <;> linarith)
        (hl.trans he'.symm))
    · have hsu : s = u := eq_of_circleMap_eq one_ne_zero
        (by rw [abs_lt]; constructor <;> linarith) (he'.trans eu.symm)
      rcases hv' with h | h <;> linarith [hs'.1, hs'.2]
  rcases htu.lt_or_gt with h | h
  · obtain ⟨hc, hh, hl', hu'⟩ := aux l u le_rfl hur.le (.inr le_rfl) ⟨hlt, h⟩
    exact ⟨_, image_subset_iff.mpr (fun t _ ↦ hm t), hc, hh, hl ▸ hl', eu ▸ hu'⟩
  · obtain ⟨hc, hh, hu', hr'⟩ := aux u r hlu.le le_rfl (.inl le_rfl) ⟨h, htr⟩
    exact ⟨_, image_subset_iff.mpr (fun t _ ↦ hm t), hc, hh, hr ▸ hr', eu ▸ hu'⟩

private theorem cap_both (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    cap a b ∩ cap b a = segment ℝ a b := by
  ext x
  change (x ∈ disk ∧ 0 ≤ h a b x) ∧ (x ∈ disk ∧ 0 ≤ h b a x) ↔ _
  rw [h_flip hab]
  constructor
  · rintro ⟨⟨hx, h₁⟩, _, h₂⟩
    exact (h_zero ha hb hab hx).mp (by linarith)
  · intro hx
    have hd : x ∈ disk := (convex_closedBall ..).segment_subset
      (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) hx
    rw [(h_zero ha hb hab hd).mpr hx]
    simp [hd]

private theorem cap_diff (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    frontier (cap a b) \ frontier (cap b a) = {x ∈ rim | 0 < h a b x} := by
  ext x
  rw [cap_rim ha hb hab, cap_rim hb ha hab.symm, segment_symm ℝ b a]
  change ((x ∈ rim ∧ 0 ≤ h a b x) ∨ x ∈ segment ℝ a b) ∧
    ¬((x ∈ rim ∧ 0 ≤ h b a x) ∨ x ∈ segment ℝ a b) ↔ x ∈ rim ∧ 0 < h a b x
  rw [h_flip hab]
  constructor
  · rintro ⟨hmem, hn⟩
    rcases hmem with ⟨hx, he⟩ | he
    · exact ⟨hx, he.lt_of_ne fun eq ↦ hn (.inl ⟨hx, by linarith⟩)⟩
    · exact (hn (.inr he)).elim
  · rintro ⟨hx, ht⟩
    refine ⟨.inl ⟨hx, ht.le⟩, ?_⟩
    rintro (⟨_, he⟩ | he)
    · linarith
    · exact ht.ne' ((h_zero ha hb hab (sphere_subset_closedBall hx)).mpr he)

private theorem cap_all (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b) :
    cap a b ∪ cap b a = disk ∧
    frontier (cap a b) ∪ frontier (cap b a) = rim ∪ segment ℝ a b := by
  constructor
  · ext x
    change (x ∈ disk ∧ 0 ≤ h a b x) ∨ (x ∈ disk ∧ 0 ≤ h b a x) ↔ _
    rw [h_flip hab]; grind
  · rw [cap_rim ha hb hab, cap_rim hb ha hab.symm, segment_symm ℝ b a]
    ext x
    simp only [mem_union, arc, mem_inter_iff, mem_ofPred_eq, h_flip hab]
    grind

/-- Any connected subset of a real line in the plane is convex. -/
public theorem convex_of_line {s : Set ℂ} (hc : IsPreconnected s) {p v : ℂ}
    (hs : ∀ x ∈ s, ∃ t : ℝ, x = p + t • v) : Convex ℝ s := by
  by_cases hv : v = 0
  · have h : s.Subsingleton := by
      intro x hx y hy
      obtain ⟨t, rfl⟩ := hs x hx
      obtain ⟨u, rfl⟩ := hs y hy
      simp [hv]
    exact h.convex
  let c (x : ℂ) := ((x - p) / v).re
  have hct : Continuous c := by unfold c; fun_prop
  have eq {x} (hx : x ∈ s) : x = p + c x • v := by
    obtain ⟨t, rfl⟩ := hs x hx
    simp [c, Complex.real_smul, hv]
  intro x hx y hy u w hu hw huw
  have ht : u * c x + w * c y ∈ c '' s := by
    rcases le_total (c x) (c y) with he | he
    · exact hc.intermediate_value hx hy hct.continuousOn ((convex_Icc _ _)
        (left_mem_Icc.mpr he) (right_mem_Icc.mpr he) hu hw huw)
    · exact hc.intermediate_value hy hx hct.continuousOn ((convex_Icc _ _)
        (right_mem_Icc.mpr he) (left_mem_Icc.mpr he) hu hw huw)
  obtain ⟨z, hz, he⟩ := ht
  have h : z = u • x + w • y := by
    calc
      z = p + (u * c x + w * c y) • v := by rw [← he, ← eq hz]
      _ = u • (p + c x • v) + w • (p + c y • v) := by
        rw [smul_add, smul_add, ← mul_smul, ← mul_smul, add_smul]
        have hp : u • p + w • p = p := by rw [← add_smul, huw, one_smul]
        rw [add_add_add_comm (u • p), hp]
      _ = _ := by rw [← eq hx, ← eq hy]
  exact h ▸ hz

/-- A nonconstant complex affine map controls distortion at every point. -/
private theorem Chart.similarity {s : Set ℂ} {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Chart s (fun z ↦ u * z + v) := by
  have hp := norm_pos_iff.mpr hu
  refine ⟨(continuous_const.mul continuous_id |>.add continuous_const).continuousOn,
    fun _ _ _ _ he ↦ mul_left_cancel₀ hu (add_right_cancel he), max ‖u‖ ‖u‖⁻¹, by positivity, ?_⟩
  intro x _
  apply Eventually.of_forall
  intro y
  rw [dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  exact ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg,
    le_trans (by rw [inv_mul_cancel_left₀ hp.ne'] : _ ≤ ‖u‖⁻¹ * (‖u‖ * dist x y))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

variable {V U W : Set ℂ} {f g : ℂ → ℂ}

private theorem closed_segment (x y : ℂ) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (lipschitzWith_lineMap _ _).continuous).isClosed

private theorem chord (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b)
    (hf : Chart rim f) (havoid : Disjoint (f '' rim) (openSegment ℝ (f a) (f b))) :
    ∃ g, Chart (rim ∪ segment ℝ a b) g ∧ EqOn g f rim ∧
      g '' segment ℝ a b = segment ℝ (f a) (f b) := by
  classical
  let u := (f b - f a) / (b - a)
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun e ↦ hab (hf.inj ha hb e.symm)))
    (sub_ne_zero.mpr hab.symm)
  let L (x : ℂ) := u * x + (f a - u * a)
  have hl : Chart (segment ℝ a b) L := Chart.similarity hu _
  have h₀ : L a = f a := by unfold L; ring
  have h₁ : L b = f b := by
    have e : u * (b - a) = f b - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
    unfold L; linear_combination e
  have hmap (t : ℝ) : L ((1 - t) • a + t • b) = (1 - t) • f a + t • f b := by
    conv_rhs => rw [← h₀, ← h₁]
    simp only [L, Complex.real_smul, ofReal_sub, ofReal_one]; ring
  let g (x : ℂ) := if x ∈ rim then f x else L x
  have hr : EqOn g f rim := fun _ hx ↦ ite_eq_left hx
  have hs : EqOn g L (segment ℝ a b) := by
    intro x hx
    by_cases hx' : x ∈ rim
    · rw [hr hx']
      rcases rim_zero ha hb hab hx' ((h_zero ha hb hab (sphere_subset_closedBall hx')).mpr hx)
        with rfl | rfl
      · exact h₀.symm
      · exact h₁.symm
    · exact ite_eq_right hx'
  have maps : g '' segment ℝ a b = segment ℝ (f a) (f b) := by
    rw [hs.image_eq, segment_eq_image, segment_eq_image, ← image_comp]
    exact congrArg (· '' Icc 0 1) (funext hmap)
  have hi : InjOn g rim := (hf.congr hr.symm).inj
  have hj : InjOn g (segment ℝ a b) := (hl.congr hs.symm).inj
  have cross {x y} (hx : x ∈ rim) (hy : y ∈ segment ℝ a b) (he : g x = g y) : x = y := by
    have hmem : g y ∈ f '' rim := ⟨x, hx, (hr hx).symm.trans he⟩
    by_cases hy' : y ∈ rim
    · exact hi hx hy' he
    have ho := mem_openSegment_of_ne_left_right (fun e : a = y ↦ hy' (e ▸ ha))
      (fun e : b = y ↦ hy' (e ▸ hb)) hy
    rw [openSegment_eq_image] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    rw [hs hy, hmap] at hmem
    exact (disjoint_left.mp havoid hmem (by rw [openSegment_eq_image]; exact ⟨t, ht, rfl⟩)).elim
  refine ⟨g, Chart.paste isClosed_sphere (closed_segment _ _)
    (hf.congr hr.symm) (hl.congr hs.symm) ?_, hr, maps⟩
  rintro x (hx | hx) y (hy | hy) he
  · exact hi hx hy he
  · exact cross hx hy he
  · exact (cross hy hx he.symm).symm
  · exact hj hx hy he

private theorem cap_mark (ha : a ∈ rim) (hb : b ∈ rim) (hab : a ≠ b)
    (hf : Chart rim f) (hm : Marking (f '' rim) V) (hva : f a ∈ V) (hvb : f b ∈ V)
    (havoid : Disjoint (f '' rim) (openSegment ℝ (f a) (f b)))
    (hg : Chart (rim ∪ segment ℝ a b) g) (he : EqOn g f rim)
    (hc : g '' segment ℝ a b = segment ℝ (f a) (f b)) :
    Marking (g '' frontier (cap a b)) (V ∩ g '' frontier (cap a b)) ∧
    (V ∩ g '' frontier (cap a b)).ncard < V.ncard := by
  let T := g '' frontier (cap a b)
  have sub : T ⊆ (f '' rim) ∪ segment ℝ (f a) (f b) := by
    unfold T
    rw [cap_rim ha hb hab, image_union, hc,
      (he.mono (show arc a b ⊆ rim from inter_subset_left)).image_eq]
    exact union_subset_union_left _ (image_mono inter_subset_left)
  have fk : IsClosed (f '' rim) := ((isCompact_sphere _ _).image_of_continuousOn hf.cont).isClosed
  constructor
  · refine ⟨hm.finite.inter_of_left _, inter_subset_right, fun s hs hcon ↦ ?_⟩
    have hn (z) (hz : z ∈ s) : z ∉ V := fun hv ↦ (hs hz).2 ⟨hv, (hs hz).1⟩
    have hd : s ∩ (f '' rim ∩ segment ℝ (f a) (f b)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx, hx', hx''⟩
      exact disjoint_left.mp havoid hx' (mem_openSegment_of_ne_left_right
        (fun e ↦ hn x hx (e ▸ hva)) (fun e ↦ hn x hx (e ▸ hvb)) hx'')
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hcon _ _ fk
      (closed_segment _ _) (fun x hx ↦ sub (hs hx).1) hd with h | h
    · exact hm.straight _ (fun x hx ↦ ⟨h hx, hn x hx⟩) hcon
    · apply convex_of_line (p := f a) (v := f b - f a) hcon
      intro x hx
      have hx' := h hx
      rw [segment_eq_image_lineMap] at hx'
      obtain ⟨t, _, rfl⟩ := hx'
      exact ⟨t, by rw [AffineMap.lineMap_apply]; exact add_comm ..⟩
  · refine ncard_lt_ncard ⟨inter_subset_left, ?_⟩ hm.finite
    intro hall
    obtain ⟨s, hs, hconn, hneg, hb', ha'⟩ := open_arc hb ha hab.symm
    have hmiss : f '' s ⊆ f '' rim \ V := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ (hs hz), fun hv ↦ ?_⟩
      obtain ⟨y, hy, hy'⟩ := (hall hv).2
      have hu : y ∈ rim ∪ segment ℝ a b := by
        rw [cap_rim ha hb hab] at hy
        exact Or.imp_left (fun h ↦ h.1) hy
      have heq : y = z := hg.inj hu (.inl (hs hz)) (hy'.trans (he (hs hz)).symm)
      subst y
      exact ((cap_diff hb ha hab.symm).symm ▸ (show z ∈ {x ∈ rim | 0 < h b a x} from
        ⟨hs hz, hneg z hz⟩) : z ∈ frontier (cap b a) \ frontier (cap a b)).2 hy
    have cv := (hm.straight _ hmiss (hconn.image _ (hf.cont.mono hs))).closure
    have hc' : closure s ⊆ rim := closure_minimal hs isClosed_sphere
    have him := (hf.cont.mono hc').image_closure
    have hh := cv.segment_subset (him (mem_image_of_mem _ ha')) (him (mem_image_of_mem _ hb'))
    have md : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    have hm' : (1 - (1/2 : ℝ)) • f a + (1/2 : ℝ) • f b ∈ openSegment ℝ (f a) (f b) := by
      rw [openSegment_eq_image]; exact ⟨_, md, rfl⟩
    exact disjoint_left.mp havoid ((closure_minimal (image_mono hs) fk)
      (hh (openSegment_subset_segment _ _ _ hm'))) hm'

/-- Reduce filling the disk to two strictly smaller polygons when a diagonal lies in the
bounded component. The unbounded component `W` witnesses which sides of the rims to use. -/
public theorem cut_disk (hf : Chart (sphere 0 1) f) (hm : Marking (f '' sphere 0 1) V)
    (hw : IsPreconnected W) (hbw : ¬ Bornology.IsBounded W) (hfr : frontier W = f '' sphere 0 1)
    (hdis : Disjoint W (f '' sphere 0 1))
    {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y)
    (hd : Disjoint (f '' sphere 0 1) (openSegment ℝ x y))
    (hw' : Disjoint W (openSegment ℝ x y))
    (ih : ∀ {s : Set ℂ} {g : ℂ → ℂ} {T : Set ℂ}, Body s → Chart (frontier s) g →
      Marking (g '' frontier s) T → T.ncard < V.ncard → ∃ F, Chart s F ∧ EqOn F g (frontier s)) :
    ∃ F, Chart (closedBall 0 1) F ∧ EqOn F f (sphere 0 1) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hm.sub hx
  obtain ⟨b, hb, rfl⟩ := hm.sub hy
  have hab : a ≠ b := ne_of_apply_ne f hne
  obtain ⟨g, hg, he, hc⟩ := chord ha hb hab hf hd
  have ha' : a ∈ rim := ha
  have hb' : b ∈ rim := hb
  obtain ⟨hun, hbd⟩ := cap_all ha' hb' hab
  obtain ⟨hm₁, h₁⟩ := cap_mark ha' hb' hab hf hm hx hy hd hg he hc
  obtain ⟨hm₂, h₂⟩ := cap_mark hb' ha' hab.symm hf hm hy hx (by rwa [openSegment_symm])
    (by rwa [segment_symm ℝ b a]) he (by rwa [segment_symm ℝ b a, segment_symm ℝ (f b) (f a)])
  have hs := cap_body ha' hb' hab
  have ht := cap_body hb' ha' hab.symm
  have hrim : Chart (frontier (cap a b) ∪ frontier (cap b a)) g := by rw [hbd]; exact hg
  obtain ⟨F, hF, eF⟩ := ih hs (hrim.mono subset_union_left) hm₁ h₁
  obtain ⟨G, hG, eG⟩ := ih ht (hrim.mono subset_union_right) hm₂ h₂
  let L (x : ℂ) := if x ∈ cap a b then F x else G x
  have eqF : EqOn L F (cap a b) := fun _ hx ↦ ite_eq_left hx
  have eqG : EqOn L G (cap b a) := by
    intro z hz
    by_cases hz' : z ∈ cap a b
    · have hm : z ∈ segment ℝ a b := (cap_both ha' hb' hab) ▸
        (show z ∈ cap a b ∩ cap b a from ⟨hz', hz⟩)
      rw [eqF hz', eF (by rw [cap_rim ha' hb' hab]; exact .inr hm),
        eG (by rw [cap_rim hb' ha' hab.symm, segment_symm ℝ b a]; exact .inr hm)]
    · exact ite_eq_right hz'
  have hL : EqOn L g (frontier (cap a b) ∪ frontier (cap b a)) := by
    rintro z (hz | hz)
    · exact (eqF (hs.comp.isClosed.frontier_subset hz)).trans (eF hz)
    · exact (eqG (ht.comp.isClosed.frontier_subset hz)).trans (eG hz)
  have hLf : EqOn L f rim := by
    intro z hz
    exact (hL (by rw [hbd]; exact .inl hz)).trans (he hz)
  refine ⟨L, ?_, hLf⟩
  change Chart disk L
  rw [← hun]
  refine paste_chord hs ht (hF.congr eqF.symm) (hG.congr eqG.symm) (hrim.congr hL.symm).inj
    hw hbw ?_ ?_ ?_ ?_
  · rw [hL.image_eq, hbd, image_union, he.image_eq, hc]
    refine disjoint_left.mpr ?_
    rintro z hz (h | h)
    · exact disjoint_left.mp hdis hz h
    exact disjoint_left.mp hw' hz (mem_openSegment_of_ne_left_right
      (fun he ↦ disjoint_left.mp hdis hz ⟨a, ha, he⟩)
      (fun he ↦ disjoint_left.mp hdis hz ⟨b, hb, he⟩) h)
  · rw [hfr, cap_diff ha' hb' hab]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, (hLf hz.1).symm⟩
  · rw [hfr, cap_diff hb' ha' hab.symm]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, (hLf hz.1).symm⟩
  · rw [cap_diff ha' hb' hab]
    exact rim_positive ha' hb' hab

end MathlibExt.Geometry.PlanarFilling
