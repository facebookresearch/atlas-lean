/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DyadicCosetTree
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Tactic

/-! # The universal cover of the mapping torus of circle doubling -/
public noncomputable section
open Function Set Topology CategoryTheory CategoryTheory.Limits
namespace DoublingCircle
local notation "I" => unitInterval
local notation "T" => UnitAddCircle

/-- The inclusion $z\mapsto(0,z)$ of the circle as the bottom end of the cylinder $I\times T$. -/
def bottom : TopCat.of T ⟶ TopCat.of (I × T) :=
  TopCat.ofHom ⟨fun z ↦ (0, z), continuous_const.prodMk continuous_id⟩

/-- The map $z\mapsto(1,2z)$ from the circle to the top end of the cylinder $I\times T$. -/
def doubled : TopCat.of T ⟶ TopCat.of (I × T) :=
  TopCat.ofHom
    ⟨fun z ↦ (1, 2 • z), continuous_const.prodMk (continuous_id.const_smul (2 : ℕ))⟩

/-- The mapping torus of circle doubling: the coequalizer of `bottom` and `doubled`. -/
abbrev Base :=
  coequalizer bottom doubled

/-- The quotient map from the cylinder $I\times T$ onto `Base`. -/
def cylinder : C(I × T, Base) :=
  (coequalizer.π bottom doubled).hom

lemma seam (z : T) : cylinder (0, z) = cylinder (1, 2 • z) :=
  ConcreteCategory.congr_hom (coequalizer.condition bottom doubled) z

lemma cylinderQ : IsQuotientMap cylinder :=
  TopCat.isQuotientMap_of_isColimit_cofork
    (Cofork.ofπ _ (coequalizer.condition bottom doubled)) (coequalizerIsCoequalizer ..)

private def normEnd (p : I × T) :=
  if p.1 = 0 then (1, 2 • p.2) else p

private structure Label where
  val : I × T

private instance labelTopology : TopologicalSpace Label := ⊤

private lemma read_cyl {s t : I} {z w : T} (hs : s ≠ 0) (ht : t ≠ 0)
    (e : cylinder (s, z) = cylinder (t, w)) : s = t ∧ z = w := by
  let k : TopCat.of (I × T) ⟶ TopCat.of Label :=
    TopCat.ofHom ⟨fun p ↦ ⟨normEnd p⟩, continuous_top⟩
  have eq : bottom ≫ k = doubled ≫ k := by
    apply TopCat.hom_ext; apply ContinuousMap.ext
    intro c; apply congrArg Label.mk; change normEnd (0, c) = normEnd (1, 2 • c)
    simp [normEnd]
  let f := coequalizer.desc k eq; have h := congrArg (fun y : Base ↦ (f y).val) e
  have ev (p : I × T) : (f (cylinder p)).val = normEnd p :=
    congrArg Label.val (ConcreteCategory.congr_hom (coequalizer.π_desc k eq) p)
  rw [ev, ev, normEnd, ite_eq_right hs, normEnd, ite_eq_right ht] at h
  exact Prod.mk.inj h

/-- A dyadic number as a real number. -/
def realValue (q : Dyadic) : ℝ :=
  q.toRat

private lemma real_unit (j : ℤ) : realValue (unit j) = (2 : ℝ) ^ j := by
  unfold realValue; rw [rat_unit]; push_cast; rfl

private lemma real_form (j z : ℤ) : realValue (form j z) = (2 : ℝ) ^ j * z := by
  unfold realValue; rw [rat_form]; push_cast; rfl

private lemma real_add (p q : Dyadic) : realValue (p + q) = realValue p + realValue q :=
  by unfold realValue; rw [Dyadic.toRat_add, Rat.cast_add]

private lemma real_mul (p q : Dyadic) : realValue (p * q) = realValue p * realValue q :=
  by unfold realValue; rw [Dyadic.toRat_mul, Rat.cast_mul]

private lemma real_neg (p : Dyadic) : realValue (-p) = -realValue p := by
  unfold realValue; rw [Dyadic.toRat_neg, Rat.cast_neg]

private lemma real_zero : realValue 0 = 0 := by
  unfold realValue
  rw [Dyadic.toRat_zero, Rat.cast_zero]

private lemma real_one : realValue 1 = 1 := by
  unfold realValue
  rw [Dyadic.toRat_one, Rat.cast_one]

/-- The real number $2^j$. -/
def scale (j : ℤ) : ℝ :=
  2 ^ j

private lemma uPos (j : ℤ) : 0 < scale j :=
  zpow_pos (by norm_num) _

private lemma uadd (i j : ℤ) : scale (i + j) = scale i * scale j :=
  zpow_add₀ (by norm_num) ..

private lemma u0 : scale 0 = 1 :=
  zpow_zero _

private lemma u1 : scale 1 = 2 :=
  zpow_one _

private lemma real_move (g : Aff) (p : Dyadic) :
    realValue (g.offset + unit g.level * p) =
      realValue g.offset + scale g.level * realValue p :=
  by rw [real_add, real_mul, real_unit]; rfl

/-- The point $(x-q)/2^j$ of the circle $\mathbb R/\mathbb Z$. -/
def phase (q : Dyadic) (j : ℤ) (x : ℝ) : T :=
  (((x - realValue q) / scale j : ℝ) : T)

private lemma phase_eq {u v : ℝ} : (u : T) = (v : T) ↔ ∃ z : ℤ, v = u + z := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; constructor
  · rintro ⟨z, h⟩; refine ⟨-z, ?_⟩; rw [zsmul_eq_mul, mul_one] at h; push_cast; linarith
  · rintro ⟨z, rfl⟩; exact ⟨-z, by simp only [zsmul_eq_mul, Int.cast_neg, mul_one]; ring⟩

private lemma phase_near {p q : Dyadic} {j : ℤ} (h : Near j p q) (x : ℝ) :
    phase p j x = phase q j x := by
  obtain ⟨z, rfl⟩ := h; apply phase_eq.mpr
  refine ⟨-z, ?_⟩; rw [real_add, real_form]
  change (_ - (realValue p + scale j * z)) / scale j = _; push_cast
  field_simp [(uPos j).ne']; ring

-- Use the upper representative of an integer level, with cylinder time in (0,1].
private def time (h : ℝ) : I :=
  ⟨h - ⌈h⌉ + 1, by linarith [Int.ceil_lt_add_one h], by linarith [Int.le_ceil h]⟩

private lemma time_pos (h : ℝ) : time h ≠ 0 := by
  intro e
  have w := congrArg Subtype.val e; change h - ⌈h⌉ + 1 = 0 at w
  linarith [Int.ceil_lt_add_one h]

private lemma time_shift (k : ℤ) (h : ℝ) : time ((k : ℝ) + h) = time h := by
  apply Subtype.ext; change ((k : ℝ) + h) - (⌈(k : ℝ) + h⌉ : ℝ) + 1 = h - (⌈h⌉ : ℝ) + 1
  rw [Int.ceil_intCast_add, Int.cast_add]; ring

/-- The product of `Tree` with the real line. -/
abbrev Up :=
  Tree × ℝ

/-- The map from `Up` to `Base` sending the point at label $q$ and height $h$, together with $x$,
to the cylinder point with time $h-\lceil h\rceil+1$ and phase $(x-q)/2^{\lceil h\rceil}$. -/
def projection (p : Up) : Base :=
  Quotient.liftOn p.1 (fun a ↦ cylinder (time a.2, phase a.1 ⌈a.2⌉ p.2))
    (by
      rintro ⟨q, h⟩ ⟨r, k⟩ ⟨e, v⟩; change h = k at e; subst k
      exact congrArg (fun u ↦ cylinder (time h, u)) (phase_near v _))

private lemma at_line (q : Dyadic) (h x : ℝ) :
    projection (along q h, x) = cylinder (time h, phase q ⌈h⌉ x) := by rfl

private lemma fractional {j : ℤ} {t : I} (ht : t ≠ 0) :
    ⌈(j : ℝ) + t.val⌉ = j + 1 ∧ time ((j : ℝ) + t.val) = t := by
  have e : ⌈(j : ℝ) + t.val⌉ = j + 1 := by
    apply Int.ceil_eq_iff.mpr; push_cast
    constructor <;>
      linarith [show (0 : ℝ) < t.val from unitInterval.pos_iff_ne_zero.mpr ht, t.2.2]
  refine ⟨e, Subtype.ext ?_⟩; change _ - ↑⌈(j : ℝ) + t.val⌉ + 1 = t.val
  rw [e, Int.cast_add, Int.cast_one]; ring

private lemma twice_phase (q : Dyadic) (j : ℤ) (x : ℝ) :
    (2 : ℕ) • phase q (j + 1) x = phase q j x := by
  unfold phase
  rw [← AddCircle.coe_nsmul]; apply congrArg (fun u : ℝ ↦ (u : T))
  rw [nsmul_eq_mul, uadd, u1]; field_simp [(uPos j).ne']; ring

/-- **The product-cover projection on a dyadic tree edge is a scaled circle phase.**

On the edge labelled by $q$ from level $j$ to $j+1$, let $0\le t\le1$ be the upward interval
coordinate and $x\in\mathbb R$ the real product coordinate. The covering projection into the
circle-doubling mapping torus is represented by $(t,[(x-q)/2^{j+1}])$, including at both
endpoints. Brackets denote reduction modulo one.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
lemma strip (q : Dyadic) (j : ℤ) (t : I) (x : ℝ) :
    projection (along q ((j : ℝ) + t.val), x) = cylinder (t, phase q (j + 1) x) := by
  rw [at_line]; by_cases e : t = 0
  · subst t; rw [Set.Icc.coe_zero, add_zero, Int.ceil_intCast, seam, twice_phase]
    have ht : time (j : ℝ) = 1 := by
      apply Subtype.ext
      change (j : ℝ) - ↑⌈(j : ℝ)⌉ + 1 = 1; rw [Int.ceil_intCast]; ring
    rw [ht]
  · rw [(fractional (j := j) e).1, (fractional (j := j) e).2]

private lemma projC : Continuous projection := by
  apply linesQ.continuous_lift_prod_left
  let e := Homeomorph.sigmaProdDistrib (X := fun _ : Dyadic ↦ ℝ) (Y := ℝ)
  let f (p : Σ _q : Dyadic, ℝ × ℝ) := projection (along p.1 p.2.1, p.2.2)
  suffices Continuous f from this.comp e.continuous
  apply continuous_sigma_iff.mpr; intro q
  let D (j : ℤ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' band j
  have cover : ⋃ j, D j = univ := by
    apply eq_univ_of_forall; intro p
    apply mem_iUnion.mpr; exact ⟨⌊p.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  apply
    (bands.preimage_continuous continuous_fst).continuous cover
      (fun _ ↦ isClosed_Icc.preimage continuous_fst)
  intro j
  apply continuousOn_iff_continuous_domRestrict.mpr
  let u (p : D j) : I :=
    ⟨p.val.1 - j, by have h := p.property.1; change (j : ℝ) ≤ p.val.1 at h; linarith, by
      have h := p.property.2; change p.val.1 ≤ j + 1 at h; linarith⟩
  have eq (p : D j) : f ⟨q, p.val⟩ = cylinder (u p, phase q (j + 1) p.val.2) := by
    have h := strip q j (u p) p.val.2
    change projection (along q ((j : ℝ) + (p.val.1 - j)), p.val.2) = _ at h
    rwa [add_sub_cancel] at h
  apply
    Continuous.congr (f := fun p : D j ↦ cylinder (u p, phase q (j + 1) p.val.2)) ?_
      (fun p ↦ (eq p).symm)
  apply cylinder.continuous.comp; apply Continuous.prodMk
  · exact
      ((continuous_fst.comp continuous_subtype_val).sub continuous_const).subtype_mk _
  · exact
      (AddCircle.continuous_mk' 1).comp
        (((continuous_snd.comp continuous_subtype_val).sub continuous_const).div_const _)

private lemma projectionQ : IsQuotientMap projection := by
  let s (p : I × ℝ) : Up := (along 0 p.1.val, 2 * p.2)
  have sc : Continuous s :=
    ((alongC 0).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.mul continuous_snd)
  apply IsQuotientMap.of_comp sc projC
  have circle : IsOpenQuotientMap (fun x : ℝ ↦ (x : T)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have eq : projection ∘ s = cylinder ∘ Prod.map id (fun x : ℝ ↦ (x : T)) := by
    ext p
    change projection (along 0 p.1.val, 2 * p.2) = cylinder (p.1, (p.2 : T))
    have h := strip 0 0 p.1 (2 * p.2); rw [Int.cast_zero, zero_add] at h; rw [h]
    apply congrArg (fun z ↦ cylinder (p.1, z)); unfold phase
    rw [real_zero, sub_zero, show (0 : ℤ) + 1 = 1 by decide, u1]
    exact congrArg (fun z : ℝ ↦ (z : T)) (by ring)
  rw [eq]; exact cylinderQ.comp (IsOpenQuotientMap.id.prodMap circle).isQuotientMap

/-- The affine map $x\mapsto\mathrm{offset}+2^{\mathrm{level}}x$ of `g` on the real line. -/
def moveReal (g : Aff) (x : ℝ) :=
  realValue g.offset + scale g.level * x

lemma real_id (x : ℝ) : moveReal 1 x = x := by
  unfold moveReal
  rw [one_coords.1, one_coords.2, real_zero, u0, one_mul, zero_add]

lemma real_comp (g k : Aff) (x : ℝ) : moveReal (g * k) x = moveReal g (moveReal k x) :=
  by unfold moveReal; rw [mul_offset, mul_level, real_move, uadd]; ring

/-- `Aff` acts on `Up` by `actTree` on the tree factor and by `moveReal` on the real factor. -/
instance affineAction : MulAction Aff Up where
  smul g p := (actTree g p.1, moveReal g p.2)
  one_smul := fun p ↦ Prod.ext (act_id p.1) (real_id p.2)
  mul_smul := fun g k p ↦ Prod.ext (act_comp g k p.1) (real_comp g k p.2)

lemma action_line (g : Aff) (q : Dyadic) (h x : ℝ) :
    g • (along q h, x) =
      (along (g.offset + unit g.level * q) ((g.level : ℝ) + h),
        realValue g.offset + scale g.level * x) :=
  Prod.ext (act_along ..) rfl

private lemma moveC (g : Aff) : Continuous (fun x : Up ↦ g • x) :=
  ((act_cont g).comp continuous_fst).prodMk
    (continuous_const.add (continuous_const.mul continuous_snd))

private lemma projection_move (g : Aff) (z : Up) : projection (g • z) = projection z := by
  rcases z with ⟨t, x⟩; obtain ⟨q, h, rfl⟩ := along_surj t
  rw [action_line, at_line, at_line, time_shift, Int.ceil_intCast_add]
  apply congrArg (fun v ↦ cylinder (time h, v)); unfold phase
  apply congrArg (fun r : ℝ ↦ (r : T)); rw [real_move, uadd]
  field_simp [(uPos g.level).ne', (uPos ⌈h⌉).ne']; ring

private lemma orbit {u v : Up} :
    projection u = projection v ↔ u ∈ MulAction.orbit Aff v := by
  constructor
  · rcases u with ⟨t, y⟩; rcases v with ⟨s, x⟩; obtain ⟨q, k, rfl⟩ := along_surj t
    obtain ⟨p, h, rfl⟩ := along_surj s; rw [at_line, at_line]; intro e
    obtain ⟨ht, hp⟩ := read_cyl (time_pos k) (time_pos h) e
    let n := ⌈k⌉ - ⌈h⌉; have nk : n + ⌈h⌉ = ⌈k⌉ := by unfold n; omega
    have hk : (n : ℝ) + h = k := by
      have eq := congrArg Subtype.val ht
      change k - ⌈k⌉ + 1 = h - ⌈h⌉ + 1 at eq; unfold n; push_cast; linarith
    obtain ⟨z, eq⟩ := phase_eq.mp hp.symm
    change (y - realValue q) / scale ⌈k⌉ = (x - realValue p) / scale ⌈h⌉ + z at eq
    let offset := q + form ⌈k⌉ z - unit n * p; let g := Aff.mk offset n; refine ⟨g, ?_⟩
    change g • (along p h, x) = (along q k, y); rw [action_line]
    change
      (along (offset + unit n * p) ((n : ℝ) + h), realValue offset + scale n * x) =
        (along q k, y)
    rw [hk]; apply Prod.ext
    · apply along_same
      exact (show Near ⌈k⌉ q (offset + unit n * p) from ⟨z, by unfold offset; abel⟩).symm
    · have sc : scale ⌈k⌉ = scale n * scale ⌈h⌉ := nk ▸ (uadd n ⌈h⌉); rw [sc] at eq
      field_simp [(uPos n).ne', (uPos ⌈h⌉).ne'] at eq
      have ro : realValue offset = realValue q + scale ⌈k⌉ * z - scale n * realValue p := by
        unfold offset
        rw [sub_eq_add_neg, real_add, real_neg, real_mul, real_unit, real_add,
          real_form]
        rfl
      rw [ro, sc]; linear_combination -eq
  · rintro ⟨g, rfl⟩; exact projection_move ..

-- A sector agrees modulo a fixed coarse lattice and lies strictly above its level.
-- A short height window isolates the integer displacement; a short real window then
-- isolates the remaining translation in that coarse lattice.
private def sector (q : Dyadic) (l : ℤ) : Set Tree :=
  {y | ∃ r t, y = along r t ∧ (l : ℝ) < t ∧ Near l q r}

private lemma sector_at (p q : Dyadic) (l : ℤ) (t : ℝ) :
    along p t ∈ sector q l ↔ (l : ℝ) < t ∧ Near l q p := by
  constructor
  · rintro ⟨r, h, e, hh, v⟩; obtain ⟨rfl, near⟩ := (along_eq ..).mp e
    have le : l ≤ ⌈t⌉ := by exact_mod_cast (hh.le.trans (Int.le_ceil t))
    exact ⟨hh, v.trans (near.symm.lower le)⟩
  · rintro ⟨h, v⟩; exact ⟨p, t, rfl, h, v⟩

private lemma sector_open (q : Dyadic) (l : ℤ) : IsOpen (sector q l) := by
  apply linesQ.isOpen_preimage.mp; apply isOpen_sigma_iff.mpr; intro p
  by_cases h : Near l q p
  · convert isOpen_Ioi (a := (l : ℝ)) using 1; ext t; change along p t ∈ sector q l ↔ _
    rw [sector_at, and_iff_left h]; rfl
  · convert isOpen_empty (X := ℝ) using 1; ext t; change along p t ∈ sector q l ↔ False
    rw [sector_at]; simp [h]

private def box (q : Dyadic) (l : ℤ) (h x : ℝ) : Set Up :=
  (sector q l ∩ height ⁻¹' Ioo (h - 1 / 3) (h + 1 / 3)) ×ˢ
    Ioo (x - scale l / 3) (x + scale l / 3)

private lemma box_open (q : Dyadic) (l : ℤ) (h x : ℝ) : IsOpen (box q l h x) :=
  ((sector_open q l).inter (isOpen_Ioo.preimage heightC)).prod isOpen_Ioo

private lemma box_disjoint (q : Dyadic) (l : ℤ) (h x : ℝ) (g : Aff) (z : Up)
    (hz : z ∈ box q l h x) (hz' : g • z ∈ box q l h x) : g = 1 := by
  rcases z with ⟨t, y⟩; obtain ⟨p, k, rfl⟩ := along_surj t; rw [action_line] at hz'
  obtain ⟨⟨near, hl, hr⟩, yl, yr⟩ := hz; obtain ⟨⟨near', hL, hR⟩, yL, yR⟩ := hz'
  change h - 1 / 3 < k at hl; change k < h + 1 / 3 at hr
  change h - 1 / 3 < (g.level : ℝ) + k at hL; change (g.level : ℝ) + k < h + 1 / 3 at hR
  have lv : g.level = 0 := by
    have a : (-1 : ℝ) < g.level := by linarith
    have b : (g.level : ℝ) < 1 := by linarith
    have aa : (-1 : ℤ) < g.level := by exact_mod_cast a
    have bb : g.level < 1 := by exact_mod_cast b
    omega
  have u : Near l q p := ((sector_at ..).mp near).2
  have v := ((sector_at ..).mp near').2; rw [lv, unit_zero, one_mul] at v
  obtain ⟨n, hn⟩ := u.symm.trans v
  change g.offset + p = p + form l n at hn
  have off : g.offset = form l n := by linear_combination hn
  change x - scale l / 3 < y at yl; change y < x + scale l / 3 at yr
  change x - scale l / 3 < realValue g.offset + scale g.level * y at yL
  change realValue g.offset + scale g.level * y < x + scale l / 3 at yR
  rw [off, real_form, lv, u0, one_mul] at yL yR
  change x - scale l / 3 < scale l * n + y at yL
  change scale l * n + y < x + scale l / 3 at yR
  have pos := uPos l
  have small : (n : ℝ) < 1 := by
    by_contra! H
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr H)]
  have large : (-1 : ℝ) < n := by
    by_contra! H
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr H)]
  have sm : n < 1 := by exact_mod_cast small
  have la : (-1 : ℤ) < n := by exact_mod_cast large
  have n0 : n = 0 := by omega
  apply Aff.extensional
  · rw [one_coords.1, off, n0]; simp [form]
  · exact lv.trans one_coords.2.symm

lemma covering : IsQuotientCoveringMap projection Aff where
  __ := projectionQ
  continuous_const_smul := moveC
  apply_eq_iff_mem_orbit := orbit
  disjoint := by
    rintro ⟨t, x⟩; obtain ⟨q, h, rfl⟩ := along_surj t; let l := ⌊h⌋ - 1
    have lt : (l : ℝ) < h := by unfold l; push_cast; linarith [Int.floor_le h]
    have inside : (along q h, x) ∈ box q l h x :=
      ⟨⟨(sector_at ..).mpr ⟨lt, Near.refl ..⟩, by change h - 1 / 3 < h; linarith, by
          change h < h + 1 / 3; linarith⟩,
        by linarith [uPos l], by linarith [uPos l]⟩
    refine ⟨_, (box_open ..).mem_nhds inside, ?_⟩; rintro g ⟨_, ⟨z, m, rfl⟩, n⟩
    exact box_disjoint _ _ _ _ _ _ m n

/-- **The circle-doubling mapping torus has a line times a dyadic tree as universal cover.**

Identify $(0,z)$ with $(1,2z)$ in the cylinder on the unit circle. The projection from the
dyadic coset tree times the real line is a quotient covering for the dyadic affine action. Its
incidence graph is a tree, and the total space is contractible and simply connected.

Source: The computation is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
theorem universal :
    IsQuotientCoveringMap projection Aff ∧
      incidence.IsTree ∧ ContractibleSpace Up ∧ SimplyConnectedSpace Up :=
  ⟨covering, incidence_tree, inferInstance, inferInstance⟩

private instance affineCont : ContinuousConstSMul Aff Up := covering.toContinuousConstSMul
private instance affineFree : IsCancelSMul Aff Up := covering.isCancelSMul

private def deckMap : Aff →* deck projection where
  toFun g := ⟨Homeomorph.smul g, funext fun _ ↦ covering.map_smul g⟩
  map_one' := by apply Subtype.ext; apply Homeomorph.ext; exact one_smul Aff
  map_mul' g k := by apply Subtype.ext; apply Homeomorph.ext; exact mul_smul g k

/-- The base point of `Up`: label $0$ and height $0$ in `Tree`, and $0$ in the real line. -/
def baseLift : Up :=
  (along 0 0, 0)

private def deckAffine : Aff ≃* deck projection := by
  apply MulEquiv.ofBijective deckMap; constructor
  · intro g k eq
    exact
      IsCancelSMul.right_cancel _ _ baseLift
        (congrArg (fun d : deck projection ↦ d • baseLift) eq)
  · intro d
    obtain ⟨g, eq⟩ := covering.apply_eq_iff_mem_orbit.mp (deck.proj_smul d baseLift)
    exact ⟨g, covering.isCoveringMap.deck_eq_of_smul_eq (e := baseLift) eq⟩

/-- The isomorphism from `BS` to the deck group of `projection`, through the affine coordinates. -/
def deckGroup : BS ≃* deck projection :=
  coordinates.trans deckAffine

/-- **Deck transformations of the circle-doubling cover act by dyadic affine maps.**

The full deck group is identified with $\mathrm{BS}(1,2)$. Write the coordinates of a group
element as $(q,k)$, and represent a tree point by a line label $p$ and real height $h$. The
transformation sends the tree point to the label $q+2^k p$ at height $k+h$ and sends the real
coordinate $x$ to $q+2^k x$.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
lemma deck_action (g : BS) (p : Dyadic) (h x : ℝ) :
    deckGroup g • (along p h, x) =
      (along ((coordinates g).offset + unit (coordinates g).level * p)
          (((coordinates g).level : ℝ) + h),
        realValue (coordinates g).offset + scale (coordinates g).level * x) :=
  action_line ..

private lemma trans_coords (q : Dyadic) : (trans q).offset = q ∧ (trans q).level = 0 :=
  by constructor <;> rfl

private lemma rise_coords (k : ℤ) : (rise k).offset = 0 ∧ (rise k).level = k := by
  constructor <;> rfl

lemma core_action (p : Dyadic) (h x : ℝ) :
    deckGroup a • (along p h, x) = (along (1 + p) h, 1 + x) := by
  rw [deck_action, generators.1, (trans_coords _).1, (trans_coords _).2, unit_zero, u0,
    real_one, Int.cast_zero, one_mul, one_mul, zero_add]

lemma stable_action (p : Dyadic) (h x : ℝ) :
    deckGroup b • (along p h, x) = (along (2 * p) (1 + h), 2 * x) := by
  rw [deck_action, generators.2, (rise_coords _).1, (rise_coords _).2, unit_one, u1,
    real_zero, zero_add, zero_add, Int.cast_one]

private def negOffset : Aff ≃* Aff where
  toFun g := ⟨-g.offset, g.level⟩
  invFun g := ⟨-g.offset, g.level⟩
  left_inv g := Aff.extensional (neg_neg _) rfl
  right_inv g := Aff.extensional (neg_neg _) rfl
  map_mul' g h := by
    apply Aff.extensional
    · change -(g * h).offset = _
      rw [mul_offset, mul_offset]
      change -(g.offset + unit g.level * h.offset) = -g.offset + unit g.level * (-h.offset)
      ring
    · rfl

-- Endpoints of lifts multiply in the opposite order. Keep the positive translation
-- marked and reverse the stable loop.
private def opposite : BS ≃* Affᵐᵒᵖ :=
  (coordinates.trans negOffset).trans (MulEquiv.inv' Aff)

private lemma inv_trans (q : Dyadic) : (trans q)⁻¹ = trans (-q) := by
  apply inv_eq_of_mul_eq_one_right; rw [← trans_add, add_neg_cancel]; rfl

private lemma inv_rise (k : ℤ) : (rise k)⁻¹ = rise (-k) := by
  apply inv_eq_of_mul_eq_one_right; rw [← rise_add, add_neg_cancel]; rfl

private lemma opp_marks :
    opposite a = MulOpposite.op (trans 1) ∧ opposite b = MulOpposite.op (rise (-1)) := by
  change
    MulOpposite.op (negOffset (coordinates a))⁻¹ = _ ∧
      MulOpposite.op (negOffset (coordinates b))⁻¹ = _
  rw [generators.1, generators.2]
  have t : negOffset (trans 1) = trans (-1) :=
    Aff.extensional
      (by
        rw [show (negOffset (trans 1)).offset = -(trans 1).offset from rfl,
          (trans_coords _).1, (trans_coords _).1])
      (by
        rw [show (negOffset (trans 1)).level = (trans 1).level from rfl,
          (trans_coords _).2, (trans_coords _).2])
  have u : negOffset (rise 1) = rise 1 := by
    apply Aff.extensional
    · change -(rise 1).offset = (rise 1).offset; rw [(rise_coords _).1, neg_zero]
    · rfl
  rw [t, u, inv_rise, inv_trans, neg_neg]; exact ⟨rfl, rfl⟩

/-- The isomorphism from the fundamental group of `Base` at `projection z` to `BS`, through the
deck group of the covering `projection`. -/
def groupAt (z : Up) : FundamentalGroup Base (projection z) ≃* BS :=
  (covering.fundamentalGroupEquiv (⟨z, rfl⟩ : projection ⁻¹' {projection z})).trans
    opposite.symm

/-- **The fundamental group of the circle-doubling mapping torus is BS(1,2).**

Form the mapping torus of the degree-two circle map by identifying $(0,z)$ with $(1,2z)$, in
additive circle notation. At each point its fundamental group is isomorphic to the presented
group $\langle a,b\mid bab^{-1}=a^2\rangle$.

Source: The computation is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
def fundamental (y : Base) : FundamentalGroup Base y ≃* BS :=
  (covering.fundamentalGroupEquiv
        (⟨(covering.surjective y).choose, (covering.surjective y).choose_spec⟩ :
          projection ⁻¹' { y })).trans
    opposite.symm

private def horizontal : C(I, Up) :=
  ⟨fun t ↦ (along 0 0, t.val), continuous_const.prodMk continuous_subtype_val⟩

private def descending : C(I, Up) :=
  ⟨fun t ↦ (along 0 (-t.val), 0),
    ((alongC _).comp continuous_subtype_val.neg).prodMk continuous_const⟩

private lemma horEnd : horizontal 1 = trans 1 • baseLift := by
  change (along 0 0, (1 : ℝ)) = trans 1 • (along 0 0, 0)
  rw [action_line, (trans_coords _).1, (trans_coords _).2, unit_zero, u0, one_mul,
    one_mul, Int.cast_zero, zero_add, real_one, add_zero, add_zero]
  refine Prod.ext ?_ (by rfl); apply along_same; rw [Int.ceil_zero]
  exact ⟨1, by simp [form, unit_zero]⟩

private lemma downEnd : descending 1 = rise (-1) • baseLift := by
  change (along 0 (-1), 0) = rise (-1) • (along 0 0, 0)
  rw [action_line, (rise_coords _).1, (rise_coords _).2, mul_zero, zero_add, real_zero,
    mul_zero, zero_add, add_zero]
  norm_num

private def closed {g : Aff} (p : C(I, Up)) (start : p 0 = baseLift)
    (finish : p 1 = g • baseLift) : Path (projection baseLift) (projection baseLift) :=
  ⟨⟨_, covering.continuous.comp p.continuous⟩, congrArg projection start,
    (congrArg projection finish).trans (covering.map_smul _)⟩

/-- The projection to `Base` of the path from `baseLift` along the real coordinate from
$0$ to $1$. -/
def fibreLoop :=
  closed horizontal rfl horEnd

/-- The projection to `Base` of the path from `baseLift` down the tree from height $0$ to
height $-1$. -/
def stableLoop :=
  closed descending
    (by change (along 0 (-(0 : ℝ)), (0 : ℝ)) = baseLift; rw [neg_zero]; rfl) downEnd

lemma fibre_at (t : I) : fibreLoop t = cylinder (1, (t.val : T)) := by
  change projection (along 0 0, t.val) = _; rw [at_line]
  have eq : time 0 = 1 := Subtype.ext (by simp [time]); rw [eq, Int.ceil_zero]
  unfold phase; rw [real_zero, sub_zero, u0, div_one]

lemma stable_at (t : I) : stableLoop t = cylinder (unitInterval.symm t, 0) := by
  change projection (along 0 (-t.val), 0) = _
  have e := strip 0 (-1) (unitInterval.symm t) 0
  change projection (along 0 (↑(-1 : ℤ) + (1 - t.val)), 0) = _ at e
  rw [show (↑(-1 : ℤ) : ℝ) + (1 - t.val) = -t.val by push_cast; ring] at e; rw [e]
  unfold phase; rw [real_zero, sub_zero, zero_div, AddCircle.coe_zero]

private lemma mark {g : Aff} (p : C(I, Up)) (s : p 0 = baseLift)
    (e : p 1 = g • baseLift) :
    opposite (groupAt baseLift (FundamentalGroup.fromPath (.mk (closed p s e)))) =
      MulOpposite.op g := by
  change opposite (opposite.symm _) = _; rw [opposite.apply_symm_apply]
  exact
    covering.fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨baseLift, rfl⟩) (γ :=
      closed p s e) (Γ := p) rfl s e

/-- **The fibre circle and descending seam loop mark the generators of the doubling-torus group.**

Base the circle-doubling mapping torus at the zero point of the seam. In the fundamental group
with multiplication traversing the right factor first, the positive fibre loop represents $a$
and the loop going downward along the zero section represents $b$ in the presentation $\langle
a,b\mid bab^{-1}=a^2\rangle$.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
lemma marked_generators :
    groupAt baseLift (FundamentalGroup.fromPath (.mk fibreLoop)) = a ∧
      groupAt baseLift (FundamentalGroup.fromPath (.mk stableLoop)) = b :=
  ⟨opposite.injective ((mark horizontal rfl horEnd).trans opp_marks.1.symm),
    opposite.injective ((mark descending _ downEnd).trans opp_marks.2.symm)⟩

lemma marked_relation :
    let A := FundamentalGroup.fromPath (.mk fibreLoop)
    let B := FundamentalGroup.fromPath (.mk stableLoop)
    B * A * B⁻¹ = A ^ 2 := by
  apply (groupAt baseLift).injective
  rw [map_mul, map_mul, map_inv, map_pow, marked_generators.1, marked_generators.2]
  simpa only [PNat.val_ofNat, pow_one] using MetaMathlibExt.BaumslagSolitar.conj_pow 1 2

end DoublingCircle
