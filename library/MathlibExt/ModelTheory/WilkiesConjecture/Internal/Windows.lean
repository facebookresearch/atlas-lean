/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Approximation

/-!
# Regular intervals and normalised Taylor windows
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MeasureTheory

noncomputable section

variable {n d : ℕ} {F : Vec (n + 1) → Vec n} {x : Vec (n + 2)}

-- The free parameter on the regular locus with a reciprocal determinant coordinate.
def abscissa (w : Vec (n + 2)) := drop w 0

-- The parameter is a continuous coordinate function.
private theorem abscissa_cont : Continuous (abscissa (n := n)) :=
  (continuous_apply 0).comp continuous_id.finTail

-- For a system of bounded degree, the lifted regular locus is closed.
private theorem chart_closed (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j)) :
    IsClosed (chartSet F) := isClosed_eq (chart_cost hF).diff.continuous continuous_const

private theorem chart_path (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    (hx : x ∈ chartSet F) :
    ∃ u : ℝ → Vec (n + 2), u (abscissa x) = x ∧
      ∀ᶠ t in 𝓝 (abscissa x), u t ∈ chartSet F ∧ abscissa (u t) = t ∧ ContinuousAt u t := by
  obtain ⟨hz, he⟩ := chart_mem hx
  have hg : ContDiff ℝ 1 (augmented F) := contDiff_pi.mpr fun j => (hF j).smooth
  obtain ⟨w, hw, _, h⟩ := inverse_branch hg hz.2 (axis_deriv (abscissa x))
    (Continuous.finCons continuous_id continuous_const) (augmented_axis.mpr ⟨rfl, hz.1⟩)
  refine ⟨extended (augmented F) ∘ w, (congrArg _ hw).trans he, ?_⟩
  filter_upwards [h] with t ht
  obtain ⟨ht₁, ht₂⟩ := augmented_axis.mp ht.1.1
  refine ⟨extended_mem (F := F) ⟨ht₂, ht.1.2⟩, ?_, ?_⟩
  · simp only [abscissa, Function.comp_apply, extended, Fin.tail_cons, ht₁]
  · have hdet := ((detJac_cost hF).diff.continuous.continuousAt.comp ht.2).inv₀ ht.1.2
    apply continuousAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hdet
    | succ i =>
      simp only [Function.comp_apply, extended, Fin.cons_succ]
      exact (continuous_apply i).continuousAt.comp ht.2

-- For a system of bounded degree, the parameter takes all nearby values on the component of a point
-- in an open part of the lifted regular locus.
private theorem chart_image_nhds (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    {O : Set (Vec (n + 2))} (ho : IsOpen O) (hx : x ∈ chartSet F ∩ O) :
    abscissa '' connectedComponentIn (chartSet F ∩ O) x ∈ 𝓝 (abscissa x) := by
  obtain ⟨u, hu, he⟩ := chart_path hF hx.1
  have hc := he.self_of_nhds.2.2
  have h₀ : ∀ᶠ t in 𝓝 (abscissa x), u t ∈ O := hc (ho.mem_nhds (hu.symm ▸ hx.2))
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and h₀)
  have hsub : u '' Ioo a b ⊆ chartSet F ∩ O := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨(hs ht).1.1, (hs ht).2⟩
  have him := (isPreconnected_Ioo.image u fun _ ht =>
    (hs ht).1.2.2.continuousWithinAt).subset_connectedComponentIn
      (show x ∈ u '' Ioo a b from ⟨_, hab, hu⟩) hsub
  exact mem_of_superset (isOpen_Ioo.mem_nhds hab) fun t ht =>
    ⟨u t, him (mem_image_of_mem _ ht), (hs ht).1.2.1⟩

-- For a system of bounded degree, the parameter is injective on every preconnected subset of the
-- lifted regular locus.
private theorem chart_inj (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    {T : Set (Vec (n + 2))} (hc : IsPreconnected T) (ht : T ⊆ chartSet F) : InjOn abscissa T := by
  obtain ⟨u, hu⟩ := chart_section hF hc ht
  exact fun x hx y hy h => (hu x hx).1.symm.trans ((congrArg u h).trans (hu y hy).1)

private theorem scalar_sard (u : ℝ → ℝ) : volume (u '' {z | HasDerivAt u 0 z}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
  · intro z hz
    have hd : HasDerivAt u 0 z := hz
    simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := {z | HasDerivAt u 0 z})
  · intro z _; simp

-- For a system of bounded degree, the critical values of a differentiable function along a
-- preconnected part of the lifted regular locus have measure zero.
private theorem branch_sard (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    {T : Set (Vec (n + 2))} (hc : IsPreconnected T) (ht : T ⊆ chartSet F)
    {p : Vec (n + 2) → ℝ} (hp : Differentiable ℝ p) :
    volume (p '' {w ∈ T | along (chartFlow F) p w = 0}) = 0 := by
  obtain ⟨u, hu⟩ := chart_section hF hc ht
  refine measure_mono_null ?_ (scalar_sard (p ∘ u))
  rintro _ ⟨w, ⟨hw, h₀⟩, rfl⟩
  obtain ⟨he, hd⟩ := hu w hw
  refine ⟨_, ?_, congrArg p he⟩
  have h := (hp _).hasFDerivAt.comp_hasDerivAt _ hd
  rw [he] at h
  change fderiv ℝ p w (flow (augmented F) (axis n 1) w) = 0 at h₀
  rwa [h₀] at h

-- For finitely many sample points with systems of bounded degree, and finitely many differentiable
-- tests positive at these points, some positive level lies below all the sample values, and
-- wherever a test takes this level on the component of the lifted regular locus through a sample
-- point, its derivative along the chart flow is nonzero.
private theorem regular_level {α ι : Type} [Finite ι] {A : Set α} (ha : A.Finite)
    (f : α → Vec (n + 1) → Vec n) (p : ι → Vec (n + 2) → ℝ) (w : α → Vec (n + 2))
    (hf : ∀ a ∈ A, ∀ j, Cost Finset.univ d (fun z => augmented (f a) z j))
    (hp : ∀ i, Differentiable ℝ (p i)) (hpos : ∀ a ∈ A, ∀ i, 0 < p i (w a)) :
    ∃ δ > 0, (∀ a ∈ A, ∀ i, δ < p i (w a)) ∧
      ∀ a ∈ A, ∀ i, ∀ z ∈ connectedComponentIn (chartSet (f a)) (w a),
        p i z = δ → along (chartFlow (f a)) (p i) z ≠ 0 := by
  let bad := fun a i => p i '' {z ∈ connectedComponentIn (chartSet (f a)) (w a) |
    along (chartFlow (f a)) (p i) z = 0}
  have hbad : volume (⋃ a ∈ A, ⋃ i, bad a i) = 0 := by
    apply (measure_biUnion_null_iff ha.countable).mpr
    intro a h
    exact measure_iUnion_null fun i => branch_sard (hf a h) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (hp i)
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ i, δ < p i (w a) :=
    ha.eventually_all.mpr fun a h => eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hpos a h i))
  obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis 0).mem_iff.mp hs
  have hn : ¬ Ioo (0 : ℝ) b ⊆ ⋃ a ∈ A, ⋃ i, bad a i := fun h =>
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne' (measure_mono_null h hbad)
  obtain ⟨δ, hδ, hnot⟩ := not_subset.mp hn
  exact ⟨δ, hδ.1, hsub hδ, fun a ha i z hz he hzero =>
    hnot (mem_biUnion ha (mem_iUnion.mpr ⟨i, z, ⟨hz, hzero⟩, he⟩))⟩

section Ends

variable {ι : Type} [Finite ι] {p : ι → Vec (n + 2) → ℝ} {δ : ℝ}

-- The part of the branch in the strict test region.
private def gated (F : Vec (n + 1) → Vec n) (p : ι → Vec (n + 2) → ℝ) (δ : ℝ) :=
  chartSet F ∩ {w | ∀ i, δ < p i w}

private theorem gated_image (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    (hp : ∀ i, Continuous (p i)) (hx : x ∈ gated F p δ) :
    abscissa '' connectedComponentIn (gated F p δ) x ∈ 𝓝 (abscissa x) := by
  apply chart_image_nhds hF _ hx
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hp i)

private theorem gated_interior (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    (hp : ∀ i, Continuous (p i)) {w : Vec (n + 2)}
    (hw : w ∈ closure (connectedComponentIn (gated F p δ) x)) (h : w ∈ gated F p δ) :
    abscissa '' closure (connectedComponentIn (gated F p δ) x) ∈ 𝓝 (abscissa w) := by
  have hop : IsOpen {w | ∀ i, δ < p i w} := by
    rw [ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hp i)
  let T := connectedComponentIn (gated F p δ) x
  have hcl : closure T ⊆ chartSet F :=
    closure_minimal ((connectedComponentIn_subset _ _).trans inter_subset_left) (chart_closed hF)
  obtain ⟨u, hu, he⟩ := chart_path hF h.1
  have hc := he.self_of_nhds.2.2
  have h₀ : ∀ᶠ t in 𝓝 (abscissa w), ∀ i, δ < p i (u t) := hc (hop.mem_nhds (hu.symm ▸ h.2))
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and h₀)
  let V := u '' Ioo a b
  have hv : IsPreconnected V := isPreconnected_Ioo.image u fun _ ht =>
    (hs ht).1.2.2.continuousWithinAt
  have hd : V ⊆ gated F p δ := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨(hs ht).1.1, (hs ht).2⟩
  have hwv : w ∈ V := ⟨_, hab, hu⟩
  have hinj := chart_inj hF (IsPreconnected.union w hw hwv
    isPreconnected_connectedComponentIn.closure hv) (union_subset hcl (hd.trans inter_subset_left))
  obtain ⟨z, hzi, hzt⟩ := mem_closure_iff.mp hw (abscissa ⁻¹' Ioo a b)
    (isOpen_Ioo.preimage abscissa_cont) hab
  have hzz : u (abscissa z) = z := hinj (Or.inr (mem_image_of_mem u hzi))
    (Or.inl (subset_closure hzt)) (hs hzi).1.2.1
  have hzv : z ∈ V := ⟨_, hzi, hzz⟩
  have hs' : V ⊆ T := by
    have := hv.subset_connectedComponentIn hzv hd
    rw [← connectedComponentIn_eq hzt] at this
    exact this
  exact mem_of_superset (isOpen_Ioo.mem_nhds hab) fun t ht =>
    ⟨u t, subset_closure (hs' (mem_image_of_mem _ ht)), (hs ht).1.2.1⟩

-- For a system of bounded degree and finitely many continuous tests, a point in a bounded strict
-- test region lies between two transverse boundary hits, on a preconnected set, if the level is
-- regular on its entire branch.
private theorem gated_ends (hF : ∀ j, Cost Finset.univ d (fun z => augmented F z j))
    (hp : ∀ i, Continuous (p i)) (hx : x ∈ gated F p δ)
    (hb : Bornology.IsBounded (gated F p δ))
    (hr : ∀ i, ∀ z ∈ connectedComponentIn (chartSet F) x,
      p i z = δ → along (chartFlow F) (p i) z ≠ 0) :
    ∃ (T : Set (Vec (n + 2))) (l r : Vec (n + 2)) (a b : ι),
      IsPreconnected T ∧ T ⊆ chartSet F ∧ (∀ w ∈ T, ∀ j, δ ≤ p j w) ∧
      l ∈ T ∧ x ∈ T ∧ r ∈ T ∧ abscissa l < abscissa x ∧ abscissa x < abscissa r ∧
      p a l = δ ∧ p b r = δ ∧ along (chartFlow F) (p a) l ≠ 0 ∧
      along (chartFlow F) (p b) r ≠ 0 := by
  let V := connectedComponentIn (gated F p δ) x
  let T := closure V
  have hs : V ⊆ gated F p δ := connectedComponentIn_subset _ _
  have hc : IsPreconnected T := isPreconnected_connectedComponentIn.closure
  have hk : IsCompact T := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (hb.subset hs).closure
  have hsub : T ⊆ chartSet F := closure_minimal (hs.trans inter_subset_left) (chart_closed hF)
  have hxt : x ∈ T := subset_closure (mem_connectedComponentIn hx)
  have hweak : ∀ w ∈ T, ∀ i, δ ≤ p i w := fun w hw i =>
    closure_minimal (fun z hz => (hs hz).2 i |>.le) (isClosed_le continuous_const (hp i)) hw
  obtain ⟨l, hl, hlm⟩ := hk.exists_isMinOn ⟨x, hxt⟩ abscissa_cont.continuousOn
  obtain ⟨r, hR, hrm⟩ := hk.exists_isMaxOn ⟨x, hxt⟩ abscissa_cont.continuousOn
  have hbound : ∀ z ∈ gated F p δ, z ∈ T → abscissa l < abscissa z ∧ abscissa z < abscissa r := by
    intro z hz hzt
    obtain ⟨a, b, ⟨ha, hb⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (gated_interior hF hp hzt hz)
    obtain ⟨c, hc₁, hc₂⟩ := exists_between ha
    obtain ⟨e, he₁, he₂⟩ := exists_between hb
    obtain ⟨u, hu, heu⟩ := h (show c ∈ Ioo a b from ⟨hc₁, hc₂.trans hb⟩)
    obtain ⟨v, hv, hev⟩ := h (show e ∈ Ioo a b from ⟨ha.trans he₁, he₂⟩)
    exact ⟨(hlm hu).trans_lt (heu.trans_lt hc₂), (he₁.trans_eq hev.symm).trans_le (hrm hv)⟩
  have hit : ∀ z ∈ T, z ∉ gated F p δ → ∃ i, p i z = δ := by
    intro z hz h
    by_contra! hh
    exact h ⟨hsub hz, fun j => (hweak z hz j).lt_of_ne (hh j).symm⟩
  obtain ⟨a, ha⟩ := hit l hl (fun h => lt_irrefl _ (hbound l h hl).1)
  obtain ⟨b, hbb⟩ := hit r hR (fun h => lt_irrefl _ (hbound r h hR).2)
  have hT := hc.subset_connectedComponentIn hxt hsub
  exact ⟨T, l, r, a, b, hc, hsub, hweak, hl, hxt, hR, (hbound x hx hxt).1, (hbound x hx hxt).2,
    ha, hbb, hr a l (hT hl) ha, hr b r (hT hR) hbb⟩

end Ends

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {k : ℕ}

-- Normalized bins for approximations of order `4k`.
abbrev ScaleBin (k : ℕ) := Bin (4 * k + 1)

-- An abbreviation of `AffineMap.lineMap` for real numbers.
abbrev mix (t a b : ℝ) : ℝ := AffineMap.lineMap a b t

private theorem gap_pos (k : ℕ) : 1 ≤ margin k := by unfold margin; simp

private theorem close_relative {x y : ℝ} (hx : narrow (k + 1) ≤ x) (hy : narrow (k + 1) ≤ y)
    (hs : logIndex (k + 1) x = logIndex (k + 1) y) : |x - y| ≤ y / margin k := by
  have hm := margin_pos k
  have hm' := margin_pos (k + 1)
  have h₁ := (le_div_iff₀ hm').mp (same_logIndex hx hy hs)
  have h₂ := (le_div_iff₀ hm').mp (same_logIndex hy hx hs.symm)
  have h₃ : margin (k + 1) = margin k + 16 := by unfold margin; push_cast; ring
  have hp := (narrow_pos _).trans_le hy
  rw [le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul, abs_le]
  rw [h₃] at h₁ h₂
  rcases le_total x y with h | h <;> constructor <;> nlinarith

-- Each bin on the unit interval admits a common approximation center and scaled radius.
theorem representative (k : ℕ) (j : Bin (k + 1)) : ∃ t r : ℝ,
    ∀ x ∈ Icc (0 : ℝ) 1, bin (k + 1) 0 1 x = j →
      t ∈ Icc (0 : ℝ) 1 ∧ ((r = 0 ∧ |x - t| ≤ narrow (k + 1)) ∨
        (0 < r ∧ Icc (t - margin k * r) (t + margin k * r) ⊆ Icc (0 : ℝ) 1 ∧ |x - t| ≤ r)) := by
  rcases j with ⟨s, _ | j⟩
  · refine ⟨if s then 0 else 1, 0, fun x hx hj => ⟨?_, Or.inl ⟨rfl, bin_none hx hj⟩⟩⟩
    split <;> simp
  · by_cases h : ∃ y ∈ Icc (0 : ℝ) 1, bin (k + 1) 0 1 y = (s, some j)
    · obtain ⟨y, hy, hy'⟩ := h
      let D := endDistance 0 1 y
      let r := D / margin k
      have h₀ : ∀ z ∈ Icc (0 : ℝ) 1, |z| ≤ 2 ^ (k + 1) := fun z hz =>
        (abs_of_nonneg hz.1).le.trans (hz.2.trans (one_le_pow₀ (by norm_num)))
      have hh := fun z (hz : z ∈ Icc (0 : ℝ) 1) => bin_some (a := 0) (b := 1)
        (s := s) (j := j) (h₀ _ (by simp)) (h₀ _ hz)
      obtain ⟨hy₁, hy₂, hy₃⟩ := hh y hy hy'
      have hm := margin_pos k
      have hr : 0 < r := div_pos ((narrow_pos _).trans_le hy₂) hm
      have he : margin k * r = D := mul_div_cancel₀ _ hm.ne'
      refine ⟨y, r, fun x hx hj => ⟨hy, Or.inr ⟨hr, ?_, ?_⟩⟩⟩
      · rw [he]
        exact Icc_subset_Icc (le_sub_comm.mpr (min_le_left _ _))
          (le_sub_iff_add_le'.mp (min_le_right _ _))
      · obtain ⟨hx₁, hx₂, hx₃⟩ := hh x hx hj
        rw [half_distance (hx₁.trans hy₁.symm)]
        exact close_relative hx₂ hy₂ (hx₃.trans hy₃.symm)
    · exact ⟨0, 0, fun x hx hj => (h ⟨x, hx, hj⟩).elim⟩

-- The chosen normalized center for each bin.
def centerWeight (k : ℕ) (j : ScaleBin k) := (representative (4 * k) j).choose

-- The chosen normalized radius for each bin.
def widthWeight (k : ℕ) (j : ScaleBin k) := (representative (4 * k) j).choose_spec.choose

private theorem near_error (hk : 0 < k) :
    2 * (narrow (4 * k + 1) * (2 * 2 ^ k)) ≤ tolerance k / 4 := by
  unfold narrow tolerance
  rw [pow_succ (2 : ℝ) (4 * k), mul_comm 4 k, pow_mul]
  have h : (2 : ℝ) ≤ 2 ^ k := (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have h₀ : (1 : ℝ) ≤ 2 ^ k := by linarith
  field_simp
  nlinarith [pow_le_pow_right₀ h₀ (show 2 ≤ 12 by decide),
    pow_le_pow_right₀ h₀ (show 4 ≤ 12 by decide),
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 10]

-- For `k > 0` and `a < b` with `b - a ≤ 2 * 2 ^ k`, every point of `[a, b]` lies in an affine
-- window with margin factor `margin (4 * k)`, or within `tolerance k / 8` of a center in `[a, b]`,
-- with radius zero.
private theorem affine_window (hk : 0 < k) {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hb : b - a ≤ 2 * 2 ^ k) : ∃ j : ScaleBin k,
    let c := mix (centerWeight k j) a b
    let r := widthWeight k j * (b - a)
    c ∈ Icc a b ∧ ((r = 0 ∧ 2 * |x - c| ≤ tolerance k / 4) ∨
      (0 < r ∧ Icc (c - margin (4 * k) * r) (c + margin (4 * k) * r) ⊆ Icc a b ∧
        x ∈ Icc (c - r) (c + r))) := by
  have hp := sub_pos.mpr hab
  let y := (x - a) / (b - a)
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
    (div_le_one hp).mpr (by linarith [hx.2])⟩
  let j := bin (4 * k + 1) 0 1 y
  let t := centerWeight k j
  let w := widthWeight k j
  let c := mix t a b
  have hc : x - c = (y - t) * (b - a) := by
    simp only [c, AffineMap.lineMap_apply_ring', y]; field_simp; ring
  have he : |x - c| = |y - t| * (b - a) := by rw [hc, abs_mul, abs_of_pos hp]
  obtain ⟨ht, H⟩ := (representative (4 * k) j).choose_spec.choose_spec y hy rfl
  have htf : t ∈ Icc (0 : ℝ) 1 := ht
  have hcin : c ∈ Icc a b := by
    simp only [c, AffineMap.lineMap_apply_ring']; constructor <;> nlinarith [htf.1, htf.2]
  refine ⟨j, hcin, ?_⟩
  rcases H with ⟨hw, hn⟩ | ⟨hw, hu, hv⟩
  · left
    have hw' : w = 0 := hw
    change w * (b - a) = 0 ∧ 2 * |x - c| ≤ _
    rw [hw', zero_mul, he]
    exact ⟨rfl, (mul_le_mul_of_nonneg_left (mul_le_mul hn hb hp.le (narrow_pos _).le)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (near_error hk)⟩
  · right
    have hw' : 0 < w := hw
    have hmw : margin (4 * k) * w ≤ t := by
      have hh := (hu (left_mem_Icc.mpr (by
        have := mul_pos (margin_pos (4 * k)) hw'
        change t - margin (4 * k) * w ≤ t + margin (4 * k) * w; linarith))).1
      exact sub_nonneg.mp hh
    have ht' : t + margin (4 * k) * w ≤ 1 := (hu (right_mem_Icc.mpr (by
      have := mul_pos (margin_pos (4 * k)) hw'
      change t - margin (4 * k) * w ≤ t + margin (4 * k) * w; linarith))).2
    refine ⟨mul_pos hw' hp, ?_, ?_⟩
    · change Icc (c - margin (4 * k) * (w * (b - a))) (c + margin (4 * k) * (w * (b - a))) ⊆ _
      simp only [c, AffineMap.lineMap_apply_ring']
      exact Icc_subset_Icc (by nlinarith [mul_le_mul_of_nonneg_right hmw hp.le])
        (by nlinarith [mul_le_mul_of_nonneg_right ht' hp.le])
    · have h₀ : |x - c| ≤ w * (b - a) := he.le.trans (mul_le_mul_of_nonneg_right hv hp.le)
      rw [abs_le] at h₀
      change x ∈ Icc (c - w * (b - a)) (c + w * (b - a))
      constructor <;> linarith [h₀.1, h₀.2]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {k : ℕ} {a b c x r B : ℝ} {J : ℕ → ℝ → ℝ}

-- The center and radius conditions for a Taylor window or a narrow endpoint strip.
private def InWindow (k : ℕ) (x a b c r : ℝ) :=
  c ∈ Icc a b ∧ ((r = 0 ∧ 2 * |x - c| ≤ tolerance k / 4) ∨
    (0 < r ∧ Icc (c - margin (4 * k) * r) (c + margin (4 * k) * r) ⊆ Icc a b ∧
      x ∈ Icc (c - r) (c + r)))

-- The normalized coefficient for the derivative indexed by `j`.
def normalized (v r : ℝ) (j : ℕ) := v / j.factorial * r ^ j

-- Every normalized monomial on a window is bounded by one.
private theorem InWindow.mode (h : InWindow k x a b c r) (j : ℕ) : |((x - c) / r) ^ j| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rcases h.2 with ⟨rfl, -⟩ | ⟨hr, -, hx⟩
  · simp
  · rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> linarith [hx.1, hx.2]

-- On an `InWindow` window, a tame jet of order `4k` with `B > 0` and values strictly bounded in
-- absolute value by `B` has normalized coefficients of orders below `4k` strictly bounded in
-- absolute value by `B`.
private theorem InWindow.coeff (h : InWindow k x a b c r) (ht : TameJets J (Icc a b) (4 * k) B)
    (hb : 0 < B) (hJ : ∀ t ∈ Icc a b, |J 0 t| < B) (j : Fin (4 * k)) :
    |normalized (J j c) r j.val| < B := by
  by_cases hj : j.val = 0
  · simpa [normalized, hj] using hJ _ h.1
  rcases h.2 with ⟨rfl, -⟩ | ⟨hr, hs, -⟩
  · simpa [normalized, zero_pow hj]
  have h₁ := ht.bound hr j.isLt.le (inner_margin hr j.isLt.le hs
    (show c ∈ Icc (c - r) (c + r) from ⟨by linarith, by linarith⟩))
  rw [normalized, abs_mul, abs_div, Nat.abs_cast, abs_pow, abs_of_pos hr, div_mul_eq_mul_div]
  refine ((div_le_self (by positivity) (show (1 : ℝ) ≤ j.val.factorial by
    exact_mod_cast Nat.factorial_pos _)).trans h₁).trans_lt ?_
  exact div_lt_self hb (one_lt_pow₀ (by norm_num) hj)

private theorem end_sum (hk : 0 < k) (J : ℕ → ℝ → ℝ) (x c : ℝ) :
    (∑ j : Fin (4 * k), normalized (J j c) 0 j.val * ((x - c) / (0 : ℝ)) ^ j.val) = J 0 c := by
  let i : Fin (4 * k) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [i, normalized]
  · intro j _ h
    have he : j.val ≠ 0 := fun h₀ => h (Fin.ext h₀)
    simp [normalized, zero_pow he]

private theorem window_precision (hk : 0 < k) (hB : B ≤ 2 ^ k) :
    B / 8 ^ (4 * k) ≤ tolerance k / 4 := by
  refine (div_le_div_of_nonneg_right hB (by positivity)).trans ?_
  rw [tolerance, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
  have h : (2 : ℝ) ^ k * 2 ^ k * 2 ^ 3 ≤ 2 ^ (3 * (4 * k)) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  field_simp
  linarith

-- On an `InWindow` window, for `x` in `[a, b]`, `k > 0`, `0 < B ≤ 2 ^ k` and a tame jet of order
-- `4k` bounded by `B` with first derivative at most two in absolute value on `[a, b]`, the
-- expansion error at `x` is at most `tolerance k / 4`.
private theorem InWindow.error (h : InWindow k x a b c r) (hk : 0 < k) (hx : x ∈ Icc a b)
    (ht : TameJets J (Icc a b) (4 * k) B) (hb : 0 < B) (hb' : B ≤ 2 ^ k)
    (hJ : ∀ t ∈ Icc a b, |J 1 t| ≤ 2) :
    |J 0 x - ∑ j : Fin (4 * k), normalized (J j c) r j.val *
        ((x - c) / r) ^ j.val| ≤ tolerance k / 4 := by
  rcases h with ⟨hc, ⟨rfl, he⟩ | ⟨hr, hi, hx'⟩⟩
  · rw [end_sum hk]
    have hd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := J 0) (f' := J 1) (C := 2)
      (fun t ht' => (ht.2.1 0 (by omega) t ht').hasDerivWithinAt)
      (fun t ht' => by rw [Real.norm_eq_abs]; exact hJ _ ht') hc hx
    simp only [Real.norm_eq_abs] at hd
    exact hd.trans he
  · simp only [normalized]
    rw [jet_expansion _ _ _ _ hr]
    exact (ht.error hb.le hr hi hx').trans (window_precision hk hb')

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {α ι : Type} {n k d e : ℕ} {A : Set α} {B δ c : ℝ}
  {L : ι → Vec (n + 2) → ℝ} {V : Vec (n + 2) → Vec (n + 2)} {w : α → Vec (n + 2)}

-- Perturb each jet by the same multiple of the exponential of the free parameter.
def tilt (V : Vec (n + 2) → Vec (n + 2)) (p : Vec (n + 2) → ℝ) (c : ℝ)
    (j : ℕ) (z : Vec (n + 2)) := (along V)^[j] p z + c * Real.exp (abscissa z)

-- An order-`j` perturbed jet has degree at most `max 1 (j*e+d)`.
theorem tilt_cost {p : Vec (n + 2) → ℝ} (hp : Cost Finset.univ d p)
    (hv : ∀ j, Cost Finset.univ e (fun z => V z j)) (c : ℝ) (j : ℕ) :
    Cost Finset.univ (max 1 (j * e + d)) (tilt V p c j) :=
  ((hp.iter_along hv j).mono (le_max_right _ _)).add
    (((Cost.exp (Finset.mem_univ (Fin.succ (0 : Fin (n + 1))))).const_mul c).mono (le_max_left _ _))

private theorem positive_slack {x y R : ℝ} (hx : |x| < R) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), |x + c * y| < R := by
  have h : Continuous (fun c : ℝ => |x + c * y|) := by fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    (h.continuousAt.eventually (eventually_lt_nhds (by simpa)))

private theorem shifted_ne (x t : ℝ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), x + c * Real.exp t ≠ 0 := by
  by_cases h : x = 0
  · subst x
    filter_upwards [self_mem_nhdsWithin] with c hc
    have : 0 < c := hc
    exact ne_of_gt (by positivity)
  · have hc : Continuous (fun c : ℝ => x + c * Real.exp t) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds (hc.continuousAt.eventually_ne (by simpa))

-- For a finite sample and finitely many functions strictly bounded in absolute value by `B`, with
-- absolute derivatives along the field at most one, one common tilt keeps the strict bound, has
-- order-one entries below two in absolute value, changes the values by at most `tolerance k / 4`,
-- and makes the formal tilted jets of orders `2` to `4k + 1` nonzero at the sample points.
private theorem choose_tilt [Finite ι] (k : ℕ) (hf : A.Finite)
    (hb : ∀ a ∈ A, ∀ i, |L i (w a)| < B) (hs : ∀ a ∈ A, ∀ i, |along V (L i) (w a)| ≤ 1) :
    ∃ c : ℝ, ∀ a ∈ A, ∀ i, |tilt V (L i) c 0 (w a)| < B ∧
      |tilt V (L i) c 1 (w a)| < 2 ∧
      |L i (w a) - tilt V (L i) c 0 (w a)| ≤ tolerance k / 4 ∧
      ∀ j : Fin (4 * k), tilt V (L i) c (j.val + 2) (w a) ≠ 0 := by
  apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine hf.eventually_all.mpr fun a ha => eventually_all.mpr fun i => ?_
  have ht : 0 < tolerance k / 4 := by unfold tolerance; positivity
  have h₀ := positive_slack (y := Real.exp (abscissa (w a))) (hb a ha i)
  have h₁ := positive_slack (y := Real.exp (abscissa (w a))) ((hs a ha i).trans_lt one_lt_two)
  have h₂ := positive_slack (x := 0) (y := Real.exp (abscissa (w a)))
    (show |(0 : ℝ)| < tolerance k / 4 by rwa [abs_zero])
  have h₃ : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j : Fin (4 * k), tilt V (L i) c (j.val + 2) (w a) ≠ 0 :=
    eventually_all.mpr fun j => shifted_ne _ _
  filter_upwards [h₀, h₁, h₂, h₃] with c hc₀ hc₁ hc₂ hc₃
  exact ⟨hc₀, hc₁, by simpa [tilt] using hc₂.le, hc₃⟩

-- The test indices are a norm bound, a parameter bound, two bounds per observable and jet
-- tests.
abbrev Gate (ι : Type) (k : ℕ) := Bool ⊕ (ι × (Bool ⊕ Fin (4 * k)))

-- The guard functions delimiting intervals of controlled derivatives.
def guards (V : Vec (n + 2) → Vec (n + 2)) (L : ι → Vec (n + 2) → ℝ) (k : ℕ) (B c R : ℝ) :
    Gate ι k → Vec (n + 2) → ℝ
  | .inl false => fun z => R - sumSq z
  | .inl true => fun z => B ^ 2 - abscissa z ^ 2
  | .inr (i, .inl false) => fun z => B ^ 2 - tilt V (L i) c 0 z ^ 2
  | .inr (i, .inl true) => fun z => 2 ^ 2 - tilt V (L i) c 1 z ^ 2
  | .inr (i, .inr j) => fun z => tilt V (L i) c (j.val + 2) z ^ 2

-- A common degree bound for all guards at derivative order `4k`.
def guardCost (d e k : ℕ) := 2 * max 1 ((4 * k + 2) * e + d)

-- The guards have degree bounded by `guardCost` in the same exponential coordinates.
theorem guards_cost (hL : ∀ i, Cost Finset.univ d (L i))
    (hv : ∀ j, Cost Finset.univ e (fun z => V z j)) (k : ℕ) (B c R : ℝ) (a : Gate ι k) :
    Cost Finset.univ (guardCost d e k) (guards V L k B c R a) := by
  have ht : ∀ i j, j ≤ 4 * k + 2 → Cost Finset.univ (guardCost d e k)
      (fun z => tilt V (L i) c j z ^ 2) := by
    intro i j hj
    exact ((tilt_cost (hL i) hv c j).mono (max_le_max le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _))).pow 2
  rcases a with (_ | _) | ⟨i, (_ | _) | j⟩
  · refine (Cost.constant R).sub ?_
    exact Cost.sum _ (F := fun j z => z j ^ 2) fun j _ =>
      (((Cost.proj j).mono (le_max_left _ _)).pow 2)
  · exact (Cost.constant (B ^ 2)).sub (((Cost.proj _).mono (le_max_left _ _)).pow 2)
  · exact (Cost.constant _).sub (ht i 0 (by omega))
  · exact (Cost.constant _).sub (ht i 1 (by omega))
  · exact ht i _ (by omega)

-- A positive guard level cuts out a bounded part of the lifted locus.
private theorem guards_bounded {F : Vec (n + 1) → Vec n} {R : ℝ} (hδ : 0 < δ) :
    Bornology.IsBounded (gated F (guards V L k B c R) δ) := by
  refine (isCompact_sumSq_le (n := n + 2) isClosed_univ R).isBounded.subset ?_
  intro z hz
  have h : δ < R - sumSq z := hz.2 (.inl false)
  exact ⟨mem_univ _, show sumSq z ≤ R by linarith⟩

-- Let `p` and `V` have bounded degree, and let `u` be an inverse of the abscissa on a preconnected
-- set, with derivative `V` there. If the tilted value is strictly bounded in absolute value by `B`
-- and the tilted jets of orders `2` to `4k + 1` do not vanish on the set, they give a tame jet of
-- order `4k` on every closed parameter interval in its image.
private theorem tame_tilt {p : Vec (n + 2) → ℝ}
    (hp : Cost Finset.univ d p) (hv : ∀ j, Cost Finset.univ e (fun z => V z j))
    {T : Set (Vec (n + 2))} (hc : IsPreconnected T) {u : ℝ → Vec (n + 2)}
    (hu : ∀ z ∈ T, u (abscissa z) = z ∧ HasDerivAt u (V z) (abscissa z))
    (hb : ∀ z ∈ T, |tilt V p c 0 z| < B)
    (hn : ∀ j : Fin (4 * k), ∀ z ∈ T, tilt V p c (j.val + 2) z ≠ 0) :
    let J := fun j t => (along V)^[j] p (u t) + c * Real.exp t
    ∀ {a b}, Icc a b ⊆ abscissa '' T → TameJets J (Icc a b) (4 * k) B := by
  intro J a b hi
  have he : ∀ j, ∀ z ∈ T, J j (abscissa z) = tilt V p c j z := by
    intro j z hz; simp only [J, tilt, (hu z hz).1]
  apply tame_of_sign ordConnected_Icc
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := hi ht
    rw [he _ z hz]; exact (hb _ hz).le
  · intro j _ t ht
    obtain ⟨z, hz, rfl⟩ := hi ht
    have hd := branch_jet (V := V) (u := u) (t := abscissa z)
      (by rw [(hu z hz).1]; exact (hu z hz).2) hp hv j
    exact hd.add ((Real.hasDerivAt_exp _).const_mul c)
  · intro j hj
    let f := tilt V p c (j + 2)
    have hfc : Continuous f := (tilt_cost hp hv c _).diff.continuous
    by_cases h : ∀ z ∈ T, f z ≤ 0
    · left
      intro t ht
      obtain ⟨z, hz, rfl⟩ := hi ht
      rw [he _ z hz]; exact h _ hz
    · push Not at h
      obtain ⟨z, hz, hpos⟩ := h
      right
      intro t ht
      obtain ⟨z', hz', rfl⟩ := hi ht
      rw [he _ z' hz']
      by_contra! hneg
      obtain ⟨v, hv, hzero⟩ := hc.intermediate_value hz' hz hfc.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg.le, hpos.le⟩)
      exact hn ⟨j, hj⟩ v hv hzero

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set

noncomputable section

variable {α ι : Type} {n d e k : ℕ} {B R c δ : ℝ} {V : Vec (n + 2) → Vec (n + 2)}
  {L : ι → Vec (n + 2) → ℝ} {F : Vec (n + 1) → Vec n} {w : Vec (n + 2)}

-- The coefficient of one mode, as a function of left end, right end and center.
def modeCoeff (V : Vec (n + 2) → Vec (n + 2)) (p : Vec (n + 2) → ℝ) (c : ℝ) (j : ScaleBin k)
    (l r u : Vec (n + 2)) (a : Fin (4 * k)) :=
  normalized (tilt V p c a.val u) (widthWeight k j * (abscissa r - abscissa l)) a.val

-- Data at the two ends and the center specifying one local approximation.
def WindowData (F : Vec (n + 1) → Vec n) (V : Vec (n + 2) → Vec (n + 2))
    (L : ι → Vec (n + 2) → ℝ) (k : ℕ) (B c R δ : ℝ) (w : Vec (n + 2))
    (a b : Gate ι k) (j : ScaleBin k) (l r u : Vec (n + 2)) :=
  let G := guards V L k B c R
  l ∈ chartSet F ∧ r ∈ chartSet F ∧ u ∈ chartSet F ∧
    G a l = δ ∧ G b r = δ ∧ along V (G a) l ≠ 0 ∧ along V (G b) r ≠ 0 ∧
    abscissa u = mix (centerWeight k j) (abscissa l) (abscissa r) ∧
    (∀ i h, |modeCoeff V (L i) c j l r u h| < B) ∧
    ∃ φ : Fin (4 * k) → ℝ, (∀ h, |φ h| ≤ 1) ∧
      ∀ i, |L i w - ∑ h, modeCoeff V (L i) c j l r u h * φ h| ≤ tolerance k / 2

private theorem guard_abs {y : ℝ} (hδ : 0 < δ) (hb : 0 < B) (h : δ ≤ B ^ 2 - y ^ 2) : |y| < B := by
  rw [← sq_lt_sq₀ (abs_nonneg _) hb.le, sq_abs]
  linarith

private theorem window_data [Finite ι] (hk : 0 < k) (hb : 0 < B) (hb' : B ≤ 2 ^ k)
    (hF : ∀ j, Cost Finset.univ e (fun z => augmented F z j))
    (hV : V = chartFlow F) (hL : ∀ i, Cost Finset.univ d (L i))
    (hδ : 0 < δ) (hw : w ∈ gated F (guards V L k B c R) δ)
    (he : ∀ i, |L i w - tilt V (L i) c 0 w| ≤ tolerance k / 4)
    (hr : ∀ a, ∀ z ∈ connectedComponentIn (chartSet F) w,
      guards V L k B c R a z = δ → along (chartFlow F) (guards V L k B c R a) z ≠ 0) :
    ∃ a b j l r u, WindowData F V L k B c R δ w a b j l r u := by
  subst V
  let V := chartFlow F
  let G := guards V L k B c R
  have hv : ∀ i, Cost Finset.univ (flowDegree (n + 1) e) (fun z => V z i) :=
    flow_cost hF (axis n 1)
  have hG : ∀ a, Continuous (G a) := fun a => (guards_cost hL hv k B c R a).diff.continuous
  obtain ⟨T, l, r, a, b, hc, ht, hweak, hl, hw', hr', hlw, hwr, hal, hbr, hda, hdb⟩ :=
    gated_ends hF hG hw (guards_bounded hδ) hr
  obtain ⟨u, hu⟩ := chart_section hF hc ht
  let I := Icc (abscissa l) (abscissa r)
  have hI : I ⊆ abscissa '' T := (hc.image _ abscissa_cont.continuousOn).ordConnected.out
    (mem_image_of_mem _ hl) (mem_image_of_mem _ hr')
  have hpar : ∀ z ∈ T, |abscissa z| < B := fun z hz => guard_abs hδ hb (hweak z hz (.inl true))
  have hwI : abscissa w ∈ I := ⟨hlw.le, hwr.le⟩
  have hlen : abscissa r - abscissa l ≤ 2 * 2 ^ k := by
    linarith [(abs_lt.mp (hpar l hl)).1, (abs_lt.mp (hpar r hr')).2]
  obtain ⟨j, hj⟩ := affine_window hk (hlw.trans hwr) hwI hlen
  let x := mix (centerWeight k j) (abscissa l) (abscissa r)
  let ρ := widthWeight k j * (abscissa r - abscissa l)
  have hwin : InWindow k (abscissa w) (abscissa l) (abscissa r) x ρ := hj
  obtain ⟨v, hvT, hx⟩ := hI hwin.1
  let J := fun i j t => (along V)^[j] (L i) (u t) + c * Real.exp t
  have hJ : ∀ i j, ∀ z ∈ T, J i j (abscissa z) = tilt V (L i) c j z := by
    intro i j z hz
    simp only [J, abscissa, (hu z hz).1, tilt]
  have hval : ∀ i, ∀ z ∈ T, |tilt V (L i) c 0 z| < B :=
    fun i z hz => guard_abs hδ hb (hweak z hz (.inr (i, .inl false)))
  have hbound : ∀ i, ∀ t ∈ I, |J i 0 t| < B := by
    intro i t ht
    obtain ⟨z, hz, rfl⟩ := hI ht
    rw [hJ i 0 z hz]; exact hval _ _ hz
  have hder : ∀ i, ∀ t ∈ I, |J i 1 t| ≤ 2 := by
    intro i t ht
    obtain ⟨z, hz, rfl⟩ := hI ht
    rw [hJ i 1 z hz]
    exact (guard_abs hδ (by norm_num : (0 : ℝ) < 2) (hweak z hz (.inr (i, .inl true)))).le
  have hjets : ∀ i, TameJets (J i) I (4 * k) B := by
    intro i
    apply tame_tilt (hL i) hv hc hu (hval i) _ hI
    intro j z hz he
    have hh : δ ≤ tilt V (L i) c (j.val + 2) z ^ 2 := hweak z hz (.inr (i, .inr j))
    rw [he] at hh; linarith
  have heq : ∀ i (h : Fin (4 * k)), modeCoeff V (L i) c j l r v h =
      normalized (J i h x) ρ h.val := by
    intro i h
    unfold modeCoeff
    rw [← hJ _ _ v hvT, hx]
  refine ⟨a, b, j, l, r, v, ht hl, ht hr', ht hvT, hal, hbr, hda, hdb, hx, ?_,
    fun h => ((abscissa w - x) / ρ) ^ h.val, fun h => hwin.mode h.val, fun i => ?_⟩
  · intro i h
    rw [heq]; exact hwin.coeff (hjets i) hb (hbound i) h
  · change |L i w - ∑ h, modeCoeff V (L i) c j l r v h * ((abscissa w - x) / ρ) ^ h.val| ≤
      tolerance k / 2
    simp only [heq]
    have h₁ := hwin.error hk hwI (hjets i) hb hb' (hder i)
    rw [hJ i 0 w hw'] at h₁
    have h₂ : tolerance k / 4 + tolerance k / 4 ≤ tolerance k / 2 := by linarith
    exact (abs_sub_le _ (tilt V (L i) c 0 w) _).trans ((add_le_add (he i) h₁).trans h₂)

-- Let `k > 0` and `0 < B ≤ 2 ^ k`. Take a finite sample of chart points of systems of bounded
-- degree that share one chart flow of bounded degree, with abscissae and finitely many observables
-- of bounded degree strictly bounded in absolute value by `B`, and absolute slopes at most one.
-- Common `c`, `R` and `δ` give `WindowData` at each sample point.
theorem choose_windows [Finite ι] (hk : 0 < k) (hb : 0 < B) (hb' : B ≤ 2 ^ k)
    {A : Set α} (hf : A.Finite) (f : α → Vec (n + 1) → Vec n) (w : α → Vec (n + 2))
    (hF : ∀ a ∈ A, ∀ j, Cost Finset.univ e (fun z => augmented (f a) z j))
    (hV : ∀ a ∈ A, V = chartFlow (f a))
    (hv : ∀ i, Cost Finset.univ (flowDegree (n + 1) e) (fun z => V z i))
    (hL : ∀ i, Cost Finset.univ d (L i)) (hw : ∀ a ∈ A, w a ∈ chartSet (f a))
    (hu : ∀ a ∈ A, |abscissa (w a)| < B) (hbound : ∀ a ∈ A, ∀ i, |L i (w a)| < B)
    (hslope : ∀ a ∈ A, ∀ i, |along V (L i) (w a)| ≤ 1) :
    ∃ c R δ, ∀ z ∈ A, ∃ a b j l r u, WindowData (f z) V L k B c R δ (w z) a b j l r u := by
  obtain ⟨c, hc⟩ := choose_tilt k hf hbound hslope
  obtain ⟨R, hR⟩ := (hf.image (sumSq ∘ w)).bddAbove
  let G := guards V L k B c (R + 1)
  have hg : ∀ j, Differentiable ℝ (G j) := fun j => (guards_cost hL hv _ _ _ _ j).diff
  have hpos : ∀ a ∈ A, ∀ j, 0 < G j (w a) := by
    intro a ha j
    rcases j with (_ | _) | ⟨i, (_ | _) | l⟩
    · have hs : sumSq (w a) ≤ R := hR (mem_image_of_mem _ ha)
      change 0 < R + 1 - sumSq (w a); linarith
    · exact sub_pos.mpr ((sq_lt_sq₀ (abs_nonneg _) hb.le).mpr (hu a ha) |>.trans_eq rfl
        |> fun h => by rwa [sq_abs] at h)
    · exact sub_pos.mpr (by simpa only [sq_abs] using
        (sq_lt_sq₀ (abs_nonneg _) hb.le).mpr (hc a ha i).1)
    · exact sub_pos.mpr (by simpa only [sq_abs] using
        (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr (hc a ha i).2.1)
    · exact sq_pos_of_ne_zero ((hc a ha i).2.2.2 l)
  obtain ⟨δ, hd, hlt, hreg⟩ := regular_level hf f G w hF hg hpos
  exact ⟨c, R + 1, δ, fun z hz => window_data hk hb hb' (hF z hz) (hV z hz) hL hd
    ⟨hw z hz, hlt z hz⟩ (fun i => (hc z hz i).2.2.1) (hreg z hz)⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
