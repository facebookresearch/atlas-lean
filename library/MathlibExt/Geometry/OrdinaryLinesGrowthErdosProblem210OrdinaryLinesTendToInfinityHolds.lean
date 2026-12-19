/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Growth of the number of ordinary lines

`MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted.ordinaryLinesTendToInfinity_holds`
proves that the number of ordinary lines tends to infinity with the size of a non-collinear
finite set in the real plane. If there are `k` ordinary lines, at most `2 * k` points lie on
them. The remaining points have distinct assignments of sides of the ordinary lines, so
there are at most `2 ^ k` of them.
-/

@[expose] public section

namespace MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted

/-- The ordinary lines of `s`: lines through two distinct points of `s` containing no other point
of `s`. -/
def ordinaryLines (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧ ∀ r ∈ s, r ∈ L → r = p ∨ r = q}

/-- Erdős Problem 210, first question: `f(n) → ∞`, where `f(n)` is the least number of ordinary
lines of `n` points in `ℝ²` not all on a line. -/
def ordinaryLinesTendToInfinity : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) → M ≤ (ordinaryLines s).ncard

section Helpers

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Line := AffineSubspace ℝ Plane

private noncomputable abbrev along (a b : Plane) (t : ℝ) : Plane := AffineMap.lineMap a b t

private lemma along_apply (a b : Plane) (t : ℝ) (i : Fin 2) :
    along a b t i = t * (b i - a i) + a i := by
  change (AffineMap.lineMap a b t) i = _
  rw [AffineMap.lineMap_apply_module']
  rfl

private lemma plane_ext {a b : Plane} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private noncomputable def lineForm (a b p : Plane) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private lemma lineForm_along (a b p q : Plane) (t : ℝ) :
    lineForm a b (along p q t) = (1 - t) * lineForm a b p + t * lineForm a b q := by
  simp only [lineForm, along_apply]
  ring

private lemma lineForm_zero_iff {a b p : Plane} (hab : a ≠ b) :
    lineForm a b p = 0 ↔ p ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro h
    unfold lineForm at h
    by_cases h₀ : b 0 = a 0
    · have h₁ : b 1 - a 1 ≠ 0 := by
        intro he
        exact hab (plane_ext h₀.symm (sub_eq_zero.mp he).symm)
      refine ⟨(p 1 - a 1) / (b 1 - a 1), plane_ext ?_ ?_⟩
      · simp only [h₀, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero,
          h₁, false_or, sub_eq_zero] at h
        simpa only [along_apply, h₀, sub_self, mul_zero, zero_add] using h.symm
      · rw [along_apply, div_mul_cancel₀ _ h₁, sub_add_cancel]
    · have hn := sub_ne_zero.mpr h₀
      refine ⟨(p 0 - a 0) / (b 0 - a 0), plane_ext ?_ ?_⟩
      · rw [along_apply, div_mul_cancel₀ _ hn, sub_add_cancel]
      · rw [along_apply]
        field_simp [hn]
        linear_combination -h
  · rintro ⟨t, rfl⟩
    simp only [lineForm, along_apply]
    ring

private lemma exists_crossing {A B : ℝ} (h : A * B < 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * A + t * B = 0 := by
  have solve {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * a + t * b = 0 := by
    have hd : 0 < a - b := sub_pos.mpr (hb.trans ha)
    refine ⟨a / (a - b), ⟨div_pos ha hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring
  rcases (mul_neg_iff.mp h) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact solve ha hb
  · obtain ⟨t, ht, he⟩ := solve (a := -A) (b := -B) (neg_pos.mpr ha) (neg_neg_iff_pos.mpr hb)
    exact ⟨t, ht, by linear_combination -he⟩

private def separatesScalars (a b c : ℝ) : Prop :=
  ((0 < b ∧ b < a) ∨ (a < b ∧ b < 0)) ∧ ((0 < c ∧ a < c) ∨ (c < a ∧ c < 0))

private lemma scalar_order (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    separatesScalars a b c ∨ separatesScalars a c b ∨
      separatesScalars b a c ∨ separatesScalars b c a ∨
      separatesScalars c a b ∨ separatesScalars c b a := by
  have ha' := lt_or_gt_of_ne ha
  have hb' := lt_or_gt_of_ne hb
  have hc' := lt_or_gt_of_ne hc
  have hab' := lt_or_gt_of_ne hab
  have hac' := lt_or_gt_of_ne hac
  have hbc' := lt_or_gt_of_ne hbc
  unfold separatesScalars
  grind

private lemma scalar_products {a b c : ℝ} (h : separatesScalars a b c) :
    b * (b - a) < 0 ∧ 0 < c * (c - a) := by
  obtain ⟨hb | hb, hc | hc⟩ := h
  all_goals
    constructor
    · first
      | exact mul_neg_of_pos_of_neg hb.1 (sub_neg.mpr hb.2)
      | exact mul_neg_of_neg_of_pos hb.2 (sub_pos.mpr hb.1)
    · first
      | exact mul_pos hc.1 (sub_pos.mpr hc.2)
      | exact mul_pos_of_neg_of_neg hc.2 (sub_neg.mpr hc.1)

private lemma crossing_forms (p x u : Plane) (a b c : ℝ) :
    let v := along p (along x u a) c
    let w := along x u b
    lineForm v w p = c * (b - a) * lineForm x u p ∧
      lineForm v w x = (c - 1) * b * lineForm x u p := by
  dsimp only
  constructor <;> simp only [lineForm, along_apply] <;> ring

private lemma earlier_line {s : Finset Plane} {p x a b : Plane}
    (hx : x ∈ line[ℝ, a, b]) (hxs : x ∉ s) (ha : a ∈ s)
    (hpL : p ∉ line[ℝ, a, b])
    (hthrough : ∀ z ∈ s, z ≠ p →
      ∃ w ∈ s, w ∈ line[ℝ, p, z] ∧ w ≠ p ∧ w ≠ z)
    {z₁ z₂ z₃ : Plane} (h₁ : z₁ ∈ s) (h₂ : z₂ ∈ s) (h₃ : z₃ ∈ s)
    (hL₁ : z₁ ∈ line[ℝ, a, b]) (hL₂ : z₂ ∈ line[ℝ, a, b]) (hL₃ : z₃ ∈ line[ℝ, a, b])
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    ∃ v ∈ s, ∃ w ∈ s, lineForm v w p * lineForm v w x < 0 := by
  have hxa : x ≠ a := fun e ↦ hxs (e.symm ▸ ha)
  have hL : line[ℝ, x, a] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hx (left_mem_affineSpan_pair ℝ a b) hxa
  have hD : lineForm x a p ≠ 0 := fun e ↦ hpL (hL ▸ (lineForm_zero_iff hxa).mp e)
  have coord {z : Plane} (hz : z ∈ line[ℝ, a, b]) : ∃ t, along x a t = z :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hL.symm ▸ hz)
  obtain ⟨t₁, rfl⟩ := coord hL₁
  obtain ⟨t₂, rfl⟩ := coord hL₂
  obtain ⟨t₃, rfl⟩ := coord hL₃
  have t_ne {t : ℝ} (ht : along x a t ∈ s) : t ≠ 0 := by
    rintro rfl
    exact hxs (by simpa [along] using ht)
  have step {i j k : ℝ} (hi : along x a i ∈ s) (hj : along x a j ∈ s)
      (hk : along x a k ∈ s) (ho : separatesScalars i j k) :
      ∃ v ∈ s, ∃ w ∈ s, lineForm v w p * lineForm v w x < 0 := by
    have hpi : along x a i ≠ p := by
      intro e
      exact hpL (hL ▸ e ▸ AffineMap.lineMap_mem_affineSpan_pair i x a)
    obtain ⟨v, hv, hvi, hvp, hv_ne⟩ := hthrough _ hi hpi
    obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hvi
    have hc₀ : c ≠ 0 := by rintro rfl; exact hvp (AffineMap.lineMap_apply_zero _ _)
    have hc₁ : c ≠ 1 := by rintro rfl; exact hv_ne (AffineMap.lineMap_apply_one _ _)
    have ⟨hj', hk'⟩ := scalar_products ho
    have hprod (t : ℝ) :
        lineForm (along p (along x a i) c) (along x a t) p *
          lineForm (along p (along x a i) c) (along x a t) x =
          (c * (c - 1)) * (t * (t - i)) * lineForm x a p ^ 2 := by
      obtain ⟨e₁, e₂⟩ := crossing_forms p x a i t c
      rw [e₁, e₂]
      ring
    rcases lt_or_gt_of_ne (mul_ne_zero hc₀ (sub_ne_zero.mpr hc₁)) with hn | hpos
    · exact ⟨_, hv, _, hk, (hprod k).trans_lt
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hk') (sq_pos_of_ne_zero hD))⟩
    · exact ⟨_, hv, _, hj, (hprod j).trans_lt
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hj') (sq_pos_of_ne_zero hD))⟩
  rcases scalar_order t₁ t₂ t₃ (t_ne h₁) (t_ne h₂) (t_ne h₃)
      (fun e ↦ h₁₂ (congrArg (along x a) e)) (fun e ↦ h₁₃ (congrArg (along x a) e))
      (fun e ↦ h₂₃ (congrArg (along x a) e)) with ho | ho | ho | ho | ho | ho
  · exact step h₁ h₂ h₃ ho
  · exact step h₁ h₃ h₂ ho
  · exact step h₂ h₁ h₃ ho
  · exact step h₂ h₃ h₁ ho
  · exact step h₃ h₁ h₂ ho
  · exact step h₃ h₂ h₁ ho

private lemma ordinaryLines_finite (s : Finset Plane) : (ordinaryLines s).Finite := by
  refine ((s.finite_toSet.prod s.finite_toSet).image
    (fun ab : Plane × Plane ↦ line[ℝ, ab.1, ab.2])).subset ?_
  rintro L ⟨a, ha, b, hb, -, rfl, -⟩
  exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private noncomputable def endpoints {s : Finset Plane} (L : ordinaryLines s) :
    {ab : Plane × Plane // ab.1 ≠ ab.2 ∧ (L : Line) = line[ℝ, ab.1, ab.2] ∧
      ∀ x ∈ s, x ∈ (L : Line) → x = ab.1 ∨ x = ab.2} :=
  Classical.indefiniteDescription _ (by
    obtain ⟨a, _, b, _, hab, he, h⟩ := L.property
    exact ⟨(a, b), hab, he, h⟩)

private noncomputable def ordinaryForm {s : Finset Plane} (L : ordinaryLines s) : Plane → ℝ :=
  lineForm (endpoints L).val.1 (endpoints L).val.2

private lemma ordinaryForm_zero_iff {s : Finset Plane} (L : ordinaryLines s) (x : Plane) :
    ordinaryForm L x = 0 ↔ x ∈ (L : Line) := by
  rw [ordinaryForm, lineForm_zero_iff (endpoints L).property.1, ← (endpoints L).property.2.1]

private lemma third_on_line {s : Finset Plane} {p z : Plane} (hp : p ∈ s) (hz : z ∈ s)
    (hzp : z ≠ p) (hfree : ∀ L : ordinaryLines s, p ∉ (L : Line)) :
    ∃ w ∈ s, w ∈ line[ℝ, p, z] ∧ w ≠ p ∧ w ≠ z := by
  by_contra h
  have hL : line[ℝ, p, z] ∈ ordinaryLines s := by
    refine ⟨p, hp, z, hz, hzp.symm, rfl, fun w hw hwL ↦ ?_⟩
    by_cases hwp : w = p
    · exact Or.inl hwp
    · exact Or.inr (by by_contra hwz; exact h ⟨w, hw, hwL, hwp, hwz⟩)
  exact hfree ⟨_, hL⟩ (left_mem_affineSpan_pair ℝ p z)

private lemma exists_off_line {s : Finset Plane} {p q : Plane}
    (hp : p ∈ s) (hs : ¬ Collinear ℝ (s : Set Plane)) :
    ∃ r ∈ s, r ∉ line[ℝ, p, q] := by
  by_contra! h
  apply hs
  have hp' : p ∈ (s : Set Plane) := hp
  rw [collinear_iff_of_mem hp']
  refine ⟨q -ᵥ p, fun r hr ↦ ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h r hr)
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

private lemma line_intersection_unique {a b c d x y : Plane} (hne : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (hxa : x ∈ line[ℝ, a, b]) (hya : y ∈ line[ℝ, a, b])
    (hxc : x ∈ line[ℝ, c, d]) (hyc : y ∈ line[ℝ, c, d]) : x = y := by
  by_contra hxy
  exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxa hya hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hxc hyc hxy))

-- Perturb the endpoint along a line through it so that no point of the configuration
-- other than the starting point lies on the resulting line of travel.
private lemma choose_endpoint {s : Finset Plane} {p q r : Plane} (hqr : q ≠ r)
    (hpqr : p ∉ line[ℝ, q, r]) (hq : ∀ L : ordinaryLines s, q ∉ (L : Line)) :
    ∃ y ∈ line[ℝ, q, r],
      (∀ L : ordinaryLines s, 0 < ordinaryForm L q * ordinaryForm L y) ∧
      (∀ w ∈ s, w ≠ p → y ∉ line[ℝ, p, w]) := by
  let near : Set ℝ := ⋂ L : ordinaryLines s,
    {t | 0 < ordinaryForm L q * ordinaryForm L (along q r t)}
  let _ := (ordinaryLines_finite s).fintype
  have hnear : IsOpen near := by
    apply isOpen_iInter_of_finite
    intro L
    apply isOpen_lt continuous_const
    unfold ordinaryForm
    simp only [lineForm_along]
    exact continuous_const.mul
      ((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const))
  have hzero : 0 ∈ near := by
    refine Set.mem_iInter.mpr fun L ↦ ?_
    change 0 < ordinaryForm L q * ordinaryForm L (along q r 0)
    rw [along, AffineMap.lineMap_apply_zero, ← pow_two]
    exact sq_pos_of_ne_zero (fun h ↦ hq L ((ordinaryForm_zero_iff L q).mp h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hnear 0 hzero
  let bad : Set ℝ := ⋃ w ∈ (s : Set Plane) \ {p}, {t | along q r t ∈ line[ℝ, p, w]}
  have hbad : bad.Finite := by
    apply s.finite_toSet.sdiff.biUnion
    intro w _
    apply Set.Subsingleton.finite
    intro t ht u hu
    apply AffineMap.lineMap_injective ℝ hqr
    exact line_intersection_unique (fun e ↦ hpqr (e ▸ left_mem_affineSpan_pair ℝ p w)) ht hu
      (AffineMap.lineMap_mem_affineSpan_pair t q r) (AffineMap.lineMap_mem_affineSpan_pair u q r)
  obtain ⟨t, ht, htbad⟩ := ((Set.Ioo_infinite hε).sdiff hbad).nonempty
  have htnear : t ∈ near :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2)
  refine ⟨along q r t, AffineMap.lineMap_mem_affineSpan_pair _ _ _, Set.mem_iInter.mp htnear, ?_⟩
  intro w hw hwp hy
  exact htbad (Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hwp⟩, hy⟩)

-- A first crossing away from the starting point must be an ordinary line.
private lemma first_ordinary_crossing {s : Finset Plane} {p q r y : Plane}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (hqr : q ≠ r)
    (hpqr : p ∉ line[ℝ, q, r]) (hy : y ∈ line[ℝ, q, r])
    (havoid : ∀ w ∈ s, w ≠ p → y ∉ line[ℝ, p, w])
    (hfree : ∀ L : ordinaryLines s, p ∉ (L : Line)) :
    ∃ L : ordinaryLines s, ∃ t ∈ Set.Ioc (0 : ℝ) 1, along p y t ∈ (L : Line) := by
  let contact (a b : Plane) : Set ℝ := {t | t ∈ Set.Ioc (0 : ℝ) 1 ∧ a ≠ b ∧
    p ∉ line[ℝ, a, b] ∧ along p y t ∈ line[ℝ, a, b]}
  let T : Set ℝ := ⋃ a ∈ (s : Set Plane), ⋃ b ∈ (s : Set Plane), contact a b
  have hpy : p ≠ y := fun e ↦ hpqr (e.symm ▸ hy)
  have hTfin : T.Finite := by
    apply s.finite_toSet.biUnion
    intro a _
    apply s.finite_toSet.biUnion
    intro b _
    apply Set.Subsingleton.finite
    rintro t ⟨_, _, hpL, ht⟩ u ⟨_, _, _, hu⟩
    apply AffineMap.lineMap_injective ℝ hpy
    exact line_intersection_unique (fun e ↦ hpL (e ▸ left_mem_affineSpan_pair ℝ p y))
      (AffineMap.lineMap_mem_affineSpan_pair t p y) (AffineMap.lineMap_mem_affineSpan_pair u p y)
      ht hu
  have hTne : T.Nonempty :=
    ⟨1, Set.mem_iUnion₂.mpr ⟨q, hq, Set.mem_iUnion₂.mpr ⟨r, hr, ⟨zero_lt_one, le_rfl⟩,
      hqr, hpqr, by simpa [along] using hy⟩⟩⟩
  obtain ⟨t, ht, hmin⟩ := Set.exists_min_image T id hTfin hTne
  obtain ⟨a, ha, hb'⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨b, hb, ht01, hab, hpL, htL⟩ := Set.mem_iUnion₂.mp hb'
  let x := along p y t
  have hxs : x ∉ s := by
    intro hx
    have hxp : x ≠ p := fun e ↦ hpL (e ▸ htL)
    have he : line[ℝ, p, x] = line[ℝ, p, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p y)
        (AffineMap.lineMap_mem_affineSpan_pair t p y) hxp.symm
    exact havoid x hx hxp (he.symm ▸ right_mem_affineSpan_pair ℝ p y)
  have hL : line[ℝ, a, b] ∈ ordinaryLines s := by
    refine ⟨a, ha, b, hb, hab, rfl, fun z hz hzL ↦ ?_⟩
    by_contra! h
    obtain ⟨v, hv, w, hw, hcross⟩ := earlier_line htL hxs ha hpL
      (fun _ hz hzp ↦ third_on_line hp hz hzp hfree) ha hb hz
      (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) hzL
      hab h.1.symm h.2.symm
    have hvw : v ≠ w := by
      rintro rfl
      simp [lineForm] at hcross
    have hpvw : p ∉ line[ℝ, v, w] := by
      intro hmem
      rw [(lineForm_zero_iff hvw).mpr hmem, zero_mul] at hcross
      exact (lt_irrefl 0) hcross
    obtain ⟨u, hu, hroot⟩ := exists_crossing hcross
    have huL : along p (along p y t) u ∈ line[ℝ, v, w] := by
      apply (lineForm_zero_iff hvw).mp
      rwa [lineForm_along]
    simp only [along, AffineMap.lineMap_lineMap_right] at huL
    have hlt : u * t < t := mul_lt_of_lt_one_left ht01.1 hu.2
    have hnew : u * t ∈ T :=
      Set.mem_iUnion₂.mpr ⟨v, hv, Set.mem_iUnion₂.mpr ⟨w, hw,
        ⟨mul_pos hu.1 ht01.1, hlt.le.trans ht01.2⟩, hvw, hpvw, huL⟩⟩
    exact (not_lt_of_ge (hmin _ hnew)) hlt
  exact ⟨⟨_, hL⟩, t, ht01, htL⟩

private lemma separate_free_points {s : Finset Plane} (hs : ¬ Collinear ℝ (s : Set Plane))
    {p q : Plane} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (hpFree : ∀ L : ordinaryLines s, p ∉ (L : Line))
    (hqFree : ∀ L : ordinaryLines s, q ∉ (L : Line)) :
    ∃ L : ordinaryLines s, ¬ (0 < ordinaryForm L p ↔ 0 < ordinaryForm L q) := by
  obtain ⟨r, hr, hroff⟩ := exists_off_line (q := q) hp hs
  have hqr : q ≠ r := fun e ↦ hroff (e ▸ right_mem_affineSpan_pair ℝ p q)
  have hpqr : p ∉ line[ℝ, q, r] := by
    intro h
    have e := affineSpan_pair_eq_of_mem_of_mem_of_ne h (left_mem_affineSpan_pair ℝ q r) hpq
    exact hroff (e.symm ▸ right_mem_affineSpan_pair ℝ q r)
  obtain ⟨y, hy, hsame, havoid⟩ := choose_endpoint hqr hpqr hqFree
  obtain ⟨L, t, ht, htL⟩ := first_ordinary_crossing hp hq hr hqr hpqr hy havoid hpFree
  refine ⟨L, fun he ↦ ?_⟩
  have hpne : ordinaryForm L p ≠ 0 := fun hz ↦ hpFree L ((ordinaryForm_zero_iff L p).mp hz)
  have hroot := (ordinaryForm_zero_iff L _).mpr htL
  change lineForm _ _ (along p y t) = 0 at hroot
  rw [lineForm_along] at hroot
  change (1 - t) * ordinaryForm L p + t * ordinaryForm L y = 0 at hroot
  have hweight : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases (mul_pos_iff.mp (hsame L)) with ⟨hq', hy'⟩ | ⟨hq', hy'⟩
  · have hp' := he.mpr hq'
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hweight hp'.le) (mul_pos ht.1 hy')).ne' hroot
  · have hp' : ordinaryForm L p < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun hpos ↦ hq'.not_gt (he.mp hpos)) hpne
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hweight hp'.le)
      (mul_neg_of_pos_of_neg ht.1 hy')).ne hroot

-- Motzkin's counting argument uses the signs at points away from all ordinary lines.
private lemma card_bound {s : Finset Plane} (hs : ¬ Collinear ℝ (s : Set Plane)) :
    s.card ≤ 2 ^ (ordinaryLines s).ncard + (ordinaryLines s).ncard * 2 := by
  classical
  let _ := (ordinaryLines_finite s).fintype
  have hcard : Fintype.card (ordinaryLines s) = (ordinaryLines s).ncard :=
    (Nat.card_eq_fintype_card).symm
  let incident (p : Plane) : Prop := ∃ L : ordinaryLines s, p ∈ (L : Line)
  let onLines := s.filter incident
  let offLines := s.filter (fun p ↦ ¬ incident p)
  have hoff {p : Plane} (hp : p ∈ offLines) : ∀ L : ordinaryLines s, p ∉ (L : Line) :=
    fun L hL ↦ (Finset.mem_filter.mp hp).2 ⟨L, hL⟩
  let signature (p : offLines) (L : ordinaryLines s) : Bool := decide (0 < ordinaryForm L p.val)
  have hinj : Function.Injective signature := by
    intro p q he
    apply Subtype.ext
    by_contra hne
    obtain ⟨L, hL⟩ := separate_free_points hs (Finset.mem_filter.mp p.property).1
      (Finset.mem_filter.mp q.property).1 hne (hoff p.property) (hoff q.property)
    exact hL (by simpa [signature] using congrFun he L)
  have hoffCard : offLines.card ≤ 2 ^ (ordinaryLines s).ncard := by
    have h := Fintype.card_le_of_injective signature hinj
    rwa [Fintype.card_fun, Fintype.card_bool, hcard, Fintype.card_coe] at h
  let chooseLine (p : onLines) : ordinaryLines s :=
    Classical.choose (Finset.mem_filter.mp p.property).2
  have hchoose (p : onLines) : p.val ∈ (chooseLine p : Line) :=
    Classical.choose_spec (Finset.mem_filter.mp p.property).2
  let tag (p : onLines) : ordinaryLines s × Bool :=
    (chooseLine p, decide (p.val = (endpoints (chooseLine p)).val.1))
  have htag : Function.Injective tag := by
    intro p q he
    apply Subtype.ext
    have hline : chooseLine p = chooseLine q := congrArg Prod.fst he
    have hbool := congrArg Prod.snd he
    change decide (p.val = (endpoints (chooseLine p)).val.1) =
      decide (q.val = (endpoints (chooseLine q)).val.1) at hbool
    rw [← hline] at hbool
    let ab := endpoints (chooseLine p)
    have hp := ab.property.2.2 p.val (Finset.mem_filter.mp p.property).1 (hchoose p)
    have hq := ab.property.2.2 q.val (Finset.mem_filter.mp q.property).1
      (hline.symm ▸ hchoose q)
    change decide (p.val = ab.val.1) = decide (q.val = ab.val.1) at hbool
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hp.trans hq.symm
    · simp [hp, hq, ab.property.1.symm] at hbool
    · simp [hp, hq, ab.property.1.symm] at hbool
    · exact hp.trans hq.symm
  have honCard : onLines.card ≤ (ordinaryLines s).ncard * 2 := by
    have h := Fintype.card_le_of_injective tag htag
    rwa [Fintype.card_prod, Fintype.card_bool, hcard, Fintype.card_coe] at h
  have hsplit : onLines.card + offLines.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) incident
  omega

end Helpers

/--
Resolved true: Motzkin proved `f(n) → ∞`, and Kelly and Moser proved `f(n) ≥ 3n/7`;
erdosproblems.com/210 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#210, https://www.erdosproblems.com/210 (status PROVED); resolution: T. S. Motzkin, The lines and
planes connecting the points of a finite set, Trans. Amer. Math. Soc. 70 (1951), 451-464; B. Green
and T. Tao, On sets defining few ordinary lines, Discrete Comput. Geom. 50 (2013), 409-468, Motzkin:
f(n) → ∞; Green-Tao (Dirac-Motzkin conjecture for large n): n ≥ n₀ points not all on a line span at
least n/2 ordinary lines (erdosproblems.com/210), https://doi.org/10.1007/s00454-013-9518-9.
-/
public theorem ordinaryLinesTendToInfinity_holds : ordinaryLinesTendToInfinity
    := by
  intro M
  refine ⟨2 ^ M + M * 2 + 1, fun s hcard hs ↦ ?_⟩
  by_contra! h
  have hpow : 2 ^ (ordinaryLines s).ncard ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide) h.le
  have hbound := card_bound hs
  omega

end MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted
