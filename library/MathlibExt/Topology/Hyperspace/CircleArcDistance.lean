/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # Exact Hausdorff distance for arcs of the length-one circle -/

public noncomputable section

open Metric Set Function Topology TopologicalSpace

namespace CircleContinuum

local notation "T" => UnitAddCircle
local notation "R" => Icc (0 : ℝ) (1 / 2)

private lemma small_dist (a b : ℝ) (h : |a - b| ≤ 1 / 2) : dist (a : T) (b : T) = |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
  simpa using h

private lemma half_bound (x y : T) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]; simpa using AddCircle.norm_le_half_period 1 (x := x-y) one_ne_zero

private lemma endpoint (x y : T) : ∃ u : ℝ, x + (u : T) = y ∧ |u| = dist x y := by
  let v := AddCircle.equivIco 1 (-(1 / 2)) (y-x)
  have h : (v.val : T) = y-x := AddCircle.coe_equivIco
  have hu : |v.val| ≤ 1 / 2 := abs_le.mpr ⟨v.prop.1, by linarith [v.prop.2]⟩
  refine ⟨v.val,by rw [h]; abel,?_⟩
  rw [dist_comm,dist_eq_norm,← h]; exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by simpa using hu)).symm

-- A shortest segment from x to y extends in that same direction all the way to an antipode.
private lemma segment (x y : T) : ∃ g : ℝ → T, g 0 = x ∧ g (dist x y) = y ∧
    ∀ a ∈ R, ∀ b ∈ R, dist (g a) (g b) = |a - b| := by
  obtain ⟨u,he,hu⟩ := endpoint x y
  have bound {a b : ℝ} (ha : a ∈ R) (hb : b ∈ R) : |a - b| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  rcases le_total 0 u with pos | neg
  · rw [abs_of_nonneg pos] at hu
    exact ⟨fun t ↦ x+(t : T),by simp,hu ▸ he,fun a ha b hb ↦ by
      rw [dist_add_left]; exact small_dist a b (bound ha hb)⟩
  · rw [abs_of_nonpos neg] at hu
    refine ⟨fun t ↦ x+((-t : ℝ) : T),by simp,?_,fun a ha b hb ↦ ?_⟩
    · simpa only [← hu,neg_neg] using he
    · have eq : |(-a)-(-b)| = |a - b| := by rw [show (-a)-(-b) = -(a-b) by ring, abs_neg]
      rw [dist_add_left,small_dist _ _ (eq ▸ bound ha hb),eq]

private lemma far (c d : T) (r : R) : ∃ x ∈ closedBall c (r : ℝ),
    dist x d = min (dist c d + r) (1 / 2) := by
  obtain ⟨g,h0,he,hd⟩ := segment d c
  let h := dist d c; let k := min (h+r) (1 / 2)
  have hm : h ∈ R := ⟨dist_nonneg,half_bound ..⟩
  have km : k ∈ R := ⟨le_min (add_nonneg hm.1 r.prop.1) (by norm_num),min_le_right ..⟩
  have hk : h ≤ k := le_min (by linarith [r.prop.1]) hm.2
  refine ⟨g k,?_,?_⟩
  · change dist (g k) c ≤ r; rw [← he,hd k km h hm,abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith [show k ≤ h+r from min_le_left ..]
  · calc dist (g k) d = dist (g k) (g 0) := by rw [h0]
         _ = k := by rw [hd k km 0 (by norm_num [Icc]),sub_zero,abs_of_nonneg km.1]
         _ = _ := by simp [k,h,dist_comm d c]

private lemma point_ball (x d : T) (s : R) :
    infDist x (closedBall d (s : ℝ)) = max (dist x d - s) 0 := by
  obtain ⟨g,h0,he,hd⟩ := segment d x
  have hm : dist d x ∈ R := ⟨dist_nonneg,half_bound ..⟩
  let k := min (dist d x) (s : ℝ)
  have km : k ∈ R := ⟨le_min dist_nonneg s.prop.1,(min_le_right ..).trans s.prop.2⟩
  have hk : g k ∈ closedBall d (s : ℝ) := by
    change dist (g k) d ≤ s; rw [← h0,hd k km 0 (by norm_num [Icc]),sub_zero,abs_of_nonneg km.1]
    exact min_le_right ..
  apply le_antisymm
  · apply (infDist_le_dist_of_mem hk).trans
    calc dist x (g k) = |dist d x - k| := by conv_lhs => rw [← he]; exact hd _ hm _ km
         _ ≤ _ := by
           rw [dist_comm x d,abs_of_nonneg (sub_nonneg.mpr (min_le_left ..))]
           dsimp [k]; grind
  · apply max_le _ infDist_nonneg; apply (le_infDist ⟨_,hk⟩).mpr; intro z hz
    linarith [mem_closedBall.mp hz,dist_triangle x z d]

/-- **Hausdorff distance between closed geodesic arcs of the circle.**

On the circle of circumference one with its geodesic metric, let $A$ and $B$ be closed balls
with centers $c,d$ and radii $r,s\in[0,1 / 2]$. Their Hausdorff distance is
$\min(d(c,d)+|r-s|,\,1 / 2-\min(r,s))$. This includes singletons and the whole circle and is
not a formula for the Euclidean chordal metric.

Source: Derived here. M. Đorić and J. Katić, [*Polynomial entropy of induced homeomorphisms on
$C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1), arXiv:2509.06037v1 (2025), §2.1, p. 3,
describe the Hausdorff metric and the hyperspace of subcontinua, not this distance formula. -/
theorem arc_distance (c d : T) (r s : R) :
    hausdorffDist (closedBall c (r : ℝ)) (closedBall d (s : ℝ)) =
      min (dist c d + |(r : ℝ)-s|) (1 / 2 - min (r : ℝ) s) := by
  wlog ord : (s : ℝ) ≤ r generalizing c d r s
  · rw [hausdorffDist_comm,dist_comm c d,min_comm (r : ℝ),abs_sub_comm]
    exact this d c s r (le_of_not_ge ord)
  rw [abs_of_nonneg (sub_nonneg.mpr ord),min_eq_right ord]
  let m := min (dist c d + r) (1 / 2) - s
  have nonneg : 0 ≤ m := sub_nonneg.mpr (le_min
    (by linarith [dist_nonneg (x := c) (y := d)]) s.prop.2)
  have eq : m = min (dist c d + ((r : ℝ)-s)) (1 / 2 - s) := by dsimp [m]; grind
  rw [← eq]; apply le_antisymm
  · apply hausdorffDist_le_of_infDist nonneg
    · intro x hx; rw [point_ball]; apply max_le _ nonneg; dsimp [m]; gcongr
      exact le_min (by linarith [mem_closedBall.mp hx,dist_triangle x c d]) (half_bound ..)
    · intro x hx; rw [point_ball]; apply max_le _ nonneg; dsimp [m]
      have h := dist_triangle x d c; rw [dist_comm d c] at h
      have hd := half_bound x c; have hh := mem_closedBall.mp hx; grind
  · obtain ⟨x,hx,farEq⟩ := far c d r
    have hh := infDist_le_hausdorffDist_of_mem (t := closedBall d (s : ℝ)) hx
      (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨c,mem_closedBall_self r.prop.1⟩
        ⟨d,mem_closedBall_self s.prop.1⟩ (isCompact_closedBall ..).isBounded
        (isCompact_closedBall ..).isBounded)
    rw [point_ball,farEq] at hh; exact (le_max_left ..).trans hh

private lemma interval_image {a b : ℝ} (size : b - a ≤ 1) :
    ((↑) : ℝ → T) '' Icc a b = closedBall (((a+b)/2 : ℝ) : T) ((b-a)/2) := by
  let m := (a+b)/2
  ext x; constructor
  · rintro ⟨t,ht,rfl⟩; change dist (t : T) (m : T) ≤ _
    have h : |t - m| ≤ (b-a)/2 := abs_le.mpr ⟨by dsimp [m]; linarith [ht.1],
      by dsimp [m]; linarith [ht.2]⟩
    rw [small_dist _ _ (h.trans (by linarith))]; exact h
  · intro hx; obtain ⟨u,eq,hu⟩ := endpoint (m : T) x
    have h : |u| ≤ (b-a)/2 := hu ▸ (mem_closedBall'.mp hx)
    refine ⟨m+u,⟨by dsimp [m]; linarith [(abs_le.mp h).1],
      by dsimp [m]; linarith [(abs_le.mp h).2]⟩,?_⟩
    rwa [QuotientAddGroup.mk_add]

/-- **All subcontinua of the circle are geodesic balls.**

A nonempty compact subset of the length-one geodesic circle is connected if and only if it
is a closed geodesic ball of radius between zero and one half.

Source: Classical arc description; M. Đorić and J. Katić, [*Polynomial entropy of induced
homeomorphisms on $C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1), arXiv:2509.06037v1
(2025), §2.1, p. 3, and the proof of Proposition 3, pp. 5–6, use this hyperspace and its arcs. The
closed-ball parameters in the geodesic metric are derived here. -/
theorem classification (K : NonemptyCompacts T) :
    IsConnected (K : Set T) ↔ ∃ (c : T) (r : R), closedBall c (r : ℝ) = K := by
  have full (c : T) : closedBall c (1 / 2 : ℝ) = univ :=
    AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero c (by norm_num)
  constructor
  · intro hK; by_cases h : (K : Set T) = univ
    · exact ⟨0,⟨1/2,by norm_num,le_rfl⟩,(full 0).trans h.symm⟩
    obtain ⟨z,hz⟩ : ∃ z, z ∉ (K : Set T) := by simpa [eq_univ_iff_forall] using h
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective z
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    have inside : (K : Set T) ⊆ e.target := fun x hx eq ↦ hz (eq ▸ hx)
    let S := e.symm '' (K : Set T)
    have hc : IsCompact S := K.isCompact.image_of_continuousOn (e.continuousOn_symm.mono inside)
    have conn : IsConnected S := hK.image _ (e.continuousOn_symm.mono inside)
    obtain ⟨l,hl⟩ := hc.exists_isLeast conn.nonempty
    obtain ⟨u,hu⟩ := hc.exists_isGreatest conn.nonempty
    have eq : Icc l u = S := (conn.isPreconnected.Icc_subset hl.1 hu.1).antisymm
      (fun x hx ↦ ⟨hl.2 hx,hu.2 hx⟩)
    have src : S ⊆ Ioo a (a+1) := by rintro x ⟨y,hy,rfl⟩; exact e.map_target (inside hy)
    have size : u-l ≤ 1 := by linarith [(src hu.1).2,(src hl.1).1]
    have hle := hl.2 hu.1
    refine ⟨(((l+u)/2 : ℝ) : T),⟨(u-l)/2,by linarith,by linarith⟩,?_⟩
    rw [← interval_image size,eq]; ext x; constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; change e (e.symm y) ∈ K; rwa [e.right_inv (inside hy)]
    · intro hx; exact ⟨e.symm x,mem_image_of_mem _ hx,e.right_inv (inside hx)⟩
  · rintro ⟨c,r,eq⟩; obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective c
    have he := interval_image (a := a-r) (b := a+r) (by linarith [r.prop.2])
    rw [show (a-r+(a+r))/2 = a by ring,show (a+r-(a-r))/2 = (r : ℝ) by ring,eq] at he
    exact he ▸ ((isConnected_Icc (by linarith [r.prop.1] : a-r ≤ a+r)).image _
      (AddCircle.continuous_mk' (1 : ℝ)).continuousOn)

/-- **Equality of closed circular arcs in center–radius coordinates.**

Two closed geodesic balls of the circle of circumference one, with radii in $[0,1/2]$,
are equal exactly when their radii agree and either their centers agree or the common
radius is one half. The latter is the whole circle for every center.

Source: Parameter equality derived here from the Hausdorff distance formula. M. Đorić and J. Katić,
[*Polynomial entropy of induced homeomorphisms on
$C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1), arXiv:2509.06037v1 (2025), §2.1 and the
proof of Proposition 3, describe the hyperspace and its arcs. -/
theorem same_arc (c d : T) (r s : R) : closedBall c (r : ℝ) = closedBall d (s : ℝ) ↔
    r = s ∧ (c = d ∨ (r : ℝ) = 1/2) := by
  have full (c : T) : closedBall c (1 / 2 : ℝ) = univ :=
    AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero c (by norm_num)
  constructor
  · intro eq; have hh := arc_distance c d r s; rw [eq,hausdorffDist_self_zero] at hh
    have ne := dist_nonneg (x := c) (y := d); have hr := r.prop.2; have hs := s.prop.2
    have alt : (dist c d = 0 ∧ (r : ℝ) = s) ∨ ((r : ℝ) = 1/2 ∧ (s : ℝ) = 1/2) := by
      rcases le_total (r : ℝ) s with o | o
      · rw [min_eq_left o,abs_of_nonpos (sub_nonpos.mpr o)] at hh; grind
      · rw [min_eq_right o,abs_of_nonneg (sub_nonneg.mpr o)] at hh; grind
    rcases alt with ⟨hd,he⟩ | ⟨he,hf⟩
    · exact ⟨Subtype.ext he,Or.inl (dist_eq_zero.mp hd)⟩
    · exact ⟨Subtype.ext (he.trans hf.symm),Or.inr he⟩
  · rintro ⟨rfl,rfl | h⟩; · rfl
    rw [h,full,full]

end CircleContinuum
