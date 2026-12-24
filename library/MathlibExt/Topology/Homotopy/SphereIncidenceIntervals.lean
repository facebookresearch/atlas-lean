/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SphereJunctions
public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Topology.Category.TopCat.QuotientPushout
public import MathlibExt.CategoryTheory.Limits.Types.PushoutOutsideRange
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Tactic

/-! # Replacing each sphere–junction incidence by an interval -/

public noncomputable section

open Set Metric Topology Function
namespace PointGluedSpheres
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0:V) 1
local notation "I" => unitInterval
-- Choose disjoint spherical neighborhoods, including when the index set is empty.
private lemma finite_radius {ι : Type} [Finite ι] (m : ι → S) (hm : Injective m) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < 1 ∧ ∀ a b, a ≠ b → 4 * r < dist (m a) (m b) := by
  classical
  let _ := Fintype.ofFinite ι
  let L : Finset ℝ :=
    insert 1
      ((Finset.univ : Finset (ι × ι)).image
        (fun p ↦ if p.1 = p.2 then 1 else dist (m p.1) (m p.2)))
  have hL : L.Nonempty := ⟨1, Finset.mem_insert_self ..⟩; let d := L.min' hL
  have positive : 0 < d := by
    have h : d ∈ L := Finset.min'_mem L hL
    rcases Finset.mem_insert.mp h with e | h
    · rw [e]; exact zero_lt_one
    · obtain ⟨⟨a, b⟩, _, e⟩ := Finset.mem_image.mp h; rw [← e]; split_ifs with eq
      · exact zero_lt_one
      · exact dist_pos.mpr (hm.ne eq)
  have ub : d ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  refine ⟨d / 8, by positivity, by linarith, ?_⟩; intro a b ne
  have v : dist (m a) (m b) ∈ L :=
    Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, ite_eq_right ne⟩)
  have := Finset.min'_le L _ v; change d ≤ _ at this; linarith

private def factor (r : ℝ) (a x : S) : ℝ :=
  min 1 (max 0 (2 - dist x a / r))

private lemma fac_bounds (r : ℝ) (a x : S) : 0 ≤ factor r a x ∧ factor r a x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma fac_one {r : ℝ} (hr : 0 < r) (a x : S) (h : dist x a ≤ r) :
    factor r a x = 1 := by
  unfold factor; apply min_eq_left
  apply le_trans _ (le_max_right ..); have e := (div_le_one hr).mpr h; linarith

private lemma fac_zero {r : ℝ} (hr : 0 < r) (a x : S) (h : 2 * r ≤ dist x a) :
    factor r a x = 0 := by
  have e : (2 : ℝ) ≤ dist x a / r := (le_div_iff₀ hr).mpr h
  simp [factor, max_eq_left (by linarith : 2 - dist x a / r ≤ 0)]

-- At most one summand is nonzero. Within radius r the full motion takes x to its mark.
private def vec {ι : Type} [Fintype ι] (m : ι → S) (r : ℝ) (p : I × S) : V :=
  p.2.val + ∑ i, (p.1.val * factor r (m i) p.2) • ((m i).val - p.2.val)

private lemma vecC {ι : Type} [Fintype ι] (m : ι → S) (r : ℝ) : Continuous (vec m r) :=
  by unfold vec factor; fun_prop

private lemma isolated {ι : Type} {m : ι → S} {r : ℝ}
    (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) {a b : ι} (ne : a ≠ b) {x : S}
    (ha : dist x (m a) ≤ 2 * r) : 2 * r ≤ dist x (m b) := by
  have h := sep a b ne
  have k := dist_triangle (m a) x (m b); rw [dist_comm (m a) x] at k; linarith

private lemma vec_at {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) (p : I × S) (i : ι)
    (hi : dist p.2 (m i) ≤ 2 * r) :
    vec m r p = p.2.val + (p.1.val * factor r (m i) p.2) • ((m i).val - p.2.val) := by
  classical
  unfold vec; rw [Finset.sum_eq_single i]
  · intro j _ ne
    rw [fac_zero hr _ _ (isolated sep ne.symm hi)]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma vec_ne {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (small : 2 * r < 1) (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) (p : I × S) :
    vec m r p ≠ 0 := by
  have hu := mem_sphere_zero_iff_norm.mp p.2.property
  by_cases h : ∃ i, dist p.2 (m i) ≤ 2 * r
  · obtain ⟨i, hi⟩ := h; rw [vec_at m hr sep p i hi]; intro e
    have ep : 0 ≤ p.1.val * factor r (m i) p.2 :=
      mul_nonneg p.1.property.1 (fac_bounds ..).1
    have eup : p.1.val * factor r (m i) p.2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right p.1.property.2 (fac_bounds r (m i) p.2).1).trans
        (by simpa only [one_mul] using (fac_bounds r (m i) p.2).2)
    have ee : (p.1.val * factor r (m i) p.2) • ((m i).val - p.2.val) = -p.2.val :=
      eq_neg_of_add_eq_zero_right e
    have en := congrArg norm ee
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ep, norm_neg, hu] at en
    have dd : ‖(m i).val - p.2.val‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_comm p.2 (m i)) ▸ hi
    nlinarith [mul_le_mul_of_nonneg_right eup (norm_nonneg ((m i).val - p.2.val))]
  · have zz (i : ι) : factor r (m i) p.2 = 0 :=
      fac_zero hr _ _ (le_of_not_ge (fun l ↦ h ⟨i, l⟩))
    simp only [vec, zz, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]; intro e
    simp [e] at hu

private def shrink {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (small : 2 * r < 1) (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) : C(I × S, S) := by
  let f := vec m r; have nz (p) : f p ≠ 0 := vec_ne m hr small sep p
  exact
    ⟨fun p ↦
      ⟨NormedSpace.normalize (f p),
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nz p))⟩,
      (((vecC m r).norm.inv₀ (fun p ↦ norm_ne_zero_iff.mpr (nz p))).smul
            (vecC m r)).subtype_mk
        _⟩

private lemma shrink0 {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (small : 2 * r < 1) (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) (x : S) :
    shrink m hr small sep (0, x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize (vec m r (0, x)) = x.val
  simp [vec,
    NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp x.property)]

private lemma shrink1 {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (small : 2 * r < 1) (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) (i : ι) (x : S)
    (hx : dist x (m i) ≤ r) : shrink m hr small sep (1, x) = m i := by
  apply Subtype.ext
  change NormedSpace.normalize (vec m r (1, x)) = _
  rw [vec_at m hr sep _ i (by change dist x (m i) ≤ 2 * r; linarith), fac_one hr _ _ hx]
  simp [NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp (m i).property)]

private lemma shrink_mark {ι : Type} [Fintype ι] (m : ι → S) {r : ℝ} (hr : 0 < r)
    (small : 2 * r < 1) (sep : ∀ a b, a ≠ b → 4 * r < dist (m a) (m b)) (i : ι) (t : I) :
    shrink m hr small sep (t, m i) = m i := by
  apply Subtype.ext
  change NormedSpace.normalize (vec m r (t, m i)) = _
  rw [vec_at m hr sep _ i (by change dist (m i) (m i) ≤ 2 * r; simp; linarith)]
  simp [NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp (m i).property)]

private def clip (x : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one x

private lemma clipC : Continuous clip :=
  continuous_projIcc (h := zero_le_one)

private lemma clip0 : clip 0 = 0 := by apply Subtype.ext; simp [clip, Set.projIcc]

private lemma clip1 : clip 1 = 1 := by apply Subtype.ext; simp [clip, Set.projIcc]

private def delay : C(I, I) :=
  ⟨fun t ↦ clip (2 * t.val - 1),
    clipC.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩

private lemma delay0 : delay 0 = 0 := by
  apply Subtype.ext
  simp [delay, clip, Set.projIcc]

private lemma delay1 : delay 1 = 1 := by
  change clip (2 * 1 - 1) = 1; norm_num
  exact clip1

private lemma delay_early (t : I) (h : t.val ≤ 1 / 2) : delay t = 0 := by
  exact Set.projIcc_of_le_left zero_le_one (show 2 * t.val - 1 ≤ 0 by linarith)

private def bump (r : ℝ) (a x : S) : I :=
  clip (1 - dist x a / r)

private lemma bumpC (r : ℝ) (a : S) : Continuous (bump r a) :=
  clipC.comp (continuous_const.sub ((continuous_id.dist continuous_const).div_const _))

private lemma bump_center (r : ℝ) (a : S) : bump r a a = 1 := by simp [bump, clip1]

private lemma bump_end {r : ℝ} (hr : 0 < r) {a x : S} (h : dist x a = r) :
    bump r a x = 0 := by simp [bump, h, hr.ne', clip0]

private lemma closed_paste {ι U Z : Type} [Finite ι] [TopologicalSpace U]
    [TopologicalSpace Z] (K : ι → Set U) (closed : ∀ i, IsClosed (K i))
    (cover : ⋃ i, K i = univ) (g : ∀ i, C(K i, Z))
    (agree : ∀ i j x (hi : x ∈ K i) (hj : x ∈ K j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩) :
    ∃ F : C(U, Z), ∀ i (x : K i), F x.val = g i x := by
  let f := Set.liftCover K (fun i ↦ g i) agree cover
  have h (i : ι) (x : K i) : f x.val = g i x := Set.liftCover_coe ..
  refine ⟨⟨f, (locallyFinite_of_finite K).continuous cover closed (fun i ↦ ?_)⟩, h⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (g i).continuous.congr (fun x ↦ (h i x).symm)

-- First shrink disjoint closed disks to their marked centers; in the second half use
-- the given paths there, with a zero time parameter at the edge of each disk.
private lemma tracks {ι Z : Type} [Finite ι] [TopologicalSpace Z] (m : ι → S)
    (hm : Injective m) (g : C(S, Z)) (q : ι → C(I, Z)) (q0 : ∀ i, q i 0 = g (m i)) :
    ∃ H : C(I × S, Z), (∀ x, H (0, x) = g x) ∧ ∀ t i, H (t, m i) = q i (delay t) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; obtain ⟨r, hr, hsmall, sep⟩ := finite_radius m hm
  let c := shrink m hr hsmall sep
  let last : C(S, Z) :=
    g.comp (c.comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩)
  let K : Option ι → Set (I × S) := fun o ↦
    o.elim {p | ∀ i, r ≤ dist p.2 (m i)} (fun i ↦ {p | dist p.2 (m i) ≤ r})
  have cl (o : Option ι) : IsClosed (K o) := by
    cases o with
    | none =>
      change IsClosed {p : I × S | ∀ i, r ≤ dist p.2 (m i)}
      rw [Set.ofPred_forall]
      exact
        isClosed_iInter
          (fun i ↦ isClosed_le continuous_const (continuous_snd.dist continuous_const))
    | some i => exact isClosed_le (continuous_snd.dist continuous_const) continuous_const
  have cover : ⋃ i, K i = univ := by
    apply eq_univ_of_forall; intro p
    apply mem_iUnion.mpr; by_cases h : ∃ i, dist p.2 (m i) ≤ r
    · obtain ⟨i, h⟩ := h; exact ⟨some i, h⟩
    · exact ⟨none, fun i ↦ le_of_not_ge (fun k ↦ h ⟨i, k⟩)⟩
  let piece (o : Option ι) : C(K o, Z) :=
    match o with
    | none =>
      ⟨fun p ↦ last p.val.2,
        last.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
    | some i =>
      ⟨fun p ↦ q i (p.val.1 * bump r (m i) p.val.2),
        (q i).continuous.comp
          ((continuous_fst.comp continuous_subtype_val).mul
            ((bumpC r (m i)).comp (continuous_snd.comp continuous_subtype_val)))⟩
  have endEq (i : ι) (t : I) (x : S) (h : dist x (m i) = r) :
    q i (t * bump r (m i) x) = last x := by
    rw [bump_end hr h, mul_zero, q0]
    change _ = g (c (1, x)); rw [shrink1 m hr hsmall sep i x h.le]
  have agree (o o' : Option ι) (p : I × S) (h : p ∈ K o) (h' : p ∈ K o') :
    piece o ⟨p, h⟩ = piece o' ⟨p, h'⟩ := by
    rcases o with _ | i <;> rcases o' with _ | j
    · rfl
    · exact (endEq j p.1 p.2 (le_antisymm h' (h j))).symm
    · exact endEq i p.1 p.2 (le_antisymm h (h' i))
    · have ij : i = j := by
        by_contra ne
        have t :=
          isolated sep ne (x := p.2)
            (show dist p.2 (m i) ≤ 2 * r by have hh : dist p.2 (m i) ≤ r := h; linarith)
        have hh : dist p.2 (m j) ≤ r := h'; linarith
      subst j; rfl
  obtain ⟨late, eval⟩ := closed_paste K cl cover piece agree
  have late0 (x : S) : late (0, x) = last x := by
    obtain ⟨o, ho⟩ := mem_iUnion.mp (cover ▸ mem_univ (0, x)); rw [eval o ⟨(0, x), ho⟩]
    cases o with
    | none => rfl
    | some i =>
      change q i (0 * bump r (m i) x) = last x; rw [zero_mul, q0]
      exact congrArg g (shrink1 m hr hsmall sep i x ho).symm
  have lateMark (i : ι) (t : I) : late (t, m i) = q i t := by
    rw [eval (some i) ⟨(t, m i), by change dist (m i) (m i) ≤ r; simpa using hr.le⟩]
    change q i (t * bump r (m i) (m i)) = _; rw [bump_center, mul_one]
  let left : C(I × S, Z) :=
    ⟨fun p ↦ g (c (clip (2 * p.1.val), p.2)),
      g.continuous.comp
        (c.continuous.comp
          ((clipC.comp
                (continuous_const.mul
                  (continuous_subtype_val.comp continuous_fst))).prodMk
            continuous_snd))⟩
  let right : C(I × S, Z) :=
    ⟨fun p ↦ late (delay p.1, p.2),
      late.continuous.comp
        ((delay.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let z (p : I × S) : Z := if p.1.val ≤ 1 / 2 then left p else right p
  have zc : Continuous z := by
    apply
      continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        left.continuous.continuousOn right.continuous.continuousOn
    intro p h; change p.1.val = 1 / 2 at h
    change g (c (clip (2 * p.1.val), p.2)) = late (delay p.1, p.2)
    rw [delay_early _ h.le, late0, show 2 * p.1.val = 1 by linarith, clip1]; rfl
  refine ⟨⟨z, zc⟩, ?_, ?_⟩
  · intro x; change z (0, x) = _; unfold z
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
    change g (c (clip (2 * 0), x)) = g x; rw [mul_zero, clip0, shrink0]
  · intro t i; change z (t, m i) = _; unfold z; split_ifs with h
    · change g (c (_, m i)) = _; rw [shrink_mark, delay_early _ h, q0]
    · exact lateMark i _

namespace Family
open CategoryTheory CategoryTheory.Limits
variable {n : ℕ} {X : Type} [TopologicalSpace X] (A : Family n X)

private abbrev Vx :=
  (Fin n × S) ⊕ A.Junction

private abbrev bd :=
  Bool × A.Flag

private abbrev lines :=
  A.Flag × I

private def onV : TopCat.of (bd A) ⟶ TopCat.of (Vx A) :=
  TopCat.ofHom
    ⟨fun p ↦ if p.1 then .inr p.2.val.2 else .inl (p.2.val.1, A.mark p.2),
      continuous_of_discreteTopology⟩

private def onE : TopCat.of (bd A) ⟶ TopCat.of (lines A) :=
  TopCat.ofHom ⟨fun p ↦ (p.2, if p.1 then 1 else 0), continuous_of_discreteTopology⟩

/-- **The incidence realization of a sphere family.**
The pushout in `TopCat` gluing a separate copy of the unit sphere for each sheet, one hub point
for each junction and one copy of the unit interval for each incidence `(i, p)`. The interval's
end $0$ is attached to the marked point of the incidence on the copy of sphere `i`, and its end
$1$ to the hub of `p`. -/
def realization : TopCat :=
  pushout (onV A) (onE A)

private def verts : C(Vx A, A.realization) :=
  (pushout.inl (onV A) (onE A)).hom

private def wires : C(lines A, A.realization) :=
  (pushout.inr (onV A) (onE A)).hom

/-- **A copied sphere in the realization.**
The map from the unit sphere onto the copy of sphere `i` in the incidence realization. -/
def piece (i : Fin n) : C(S, A.realization) :=
  (verts A).comp
    ⟨fun x ↦ .inl (i, x), continuous_inl.comp (continuous_const.prodMk continuous_id)⟩

/-- **The hubs of the realization.**
The map sending each junction to its hub in the incidence realization. -/
def hub : C(A.Junction, A.realization) :=
  (verts A).comp ⟨Sum.inr, continuous_inr⟩

/-- **The interval of an incidence in the realization.**
The map from the unit interval onto the interval of the incidence in the incidence
realization. -/
def wire (e : A.Flag) : C(I, A.realization) :=
  (wires A).comp ⟨fun t ↦ (e, t), continuous_const.prodMk continuous_id⟩

/-- **The ends of an incidence interval.**
The interval of an incidence `(i, p)` is at the marked point of the copy of sphere `i` at time
$0$, and at the hub of `p` at time $1$. -/
lemma wire_ends (e : A.Flag) :
    A.wire e 0 = A.piece e.val.1 (A.mark e) ∧ A.wire e 1 = A.hub e.val.2 := by
  have h := ConcreteCategory.congr_hom (pushout.condition (f := onV A) (g := onE A))
  exact ⟨(h (false, e)).symm, (h (true, e)).symm⟩

/-- **The points of the realization.**
Every point of the incidence realization lies on a copied sphere, is a hub, or lies on an
incidence interval. -/
lemma cases_point (p : A.realization) :
    (∃ i x, A.piece i x = p) ∨ (∃ j, A.hub j = p) ∨ ∃ e t, A.wire e t = p := by
  have sq := (IsPushout.of_hasPushout (onV A) (onE A)).map (forget TopCat)
  rcases Types.eq_or_eq_of_isPushout sq p with ⟨⟨i, x⟩ | j, h⟩ | ⟨⟨e, t⟩, h⟩
  · exact .inl ⟨i, x, h⟩
  · exact .inr (.inl ⟨j, h⟩)
  · exact .inr (.inr ⟨e, t, h⟩)

private def pack {ι Z Y : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace Z] [TopologicalSpace Y] (g : ι → C(Y, Z)) : C(ι × Y, Z) :=
  ⟨fun p ↦ g p.1 p.2, continuous_prod_of_discrete_left.mpr (fun i ↦ (g i).continuous)⟩

/-- **Maps out of the realization.**
Take continuous maps `s i` from the unit sphere to a space `Z`, a point `j p` of `Z` for each
junction and a continuous path `e a` in `Z` for each incidence, such that the path of an
incidence `(i, p)` starts at the image under `s i` of its marked point and ends at `j p`. Then
there is a unique continuous map from the incidence realization to `Z` that agrees with `s i`
on the copy of sphere `i`, sends each hub to `j p` and agrees with `e a` on each interval. -/
lemma assemble {Z : Type} [TopologicalSpace Z] (s : Fin n → C(S, Z)) (j : A.Junction → Z)
    (e : A.Flag → C(I, Z)) (h : ∀ a, e a 0 = s a.val.1 (A.mark a) ∧ e a 1 = j a.val.2) :
    ∃! g : C(A.realization, Z),
      (∀ i x, g (A.piece i x) = s i x) ∧
        (∀ p, g (A.hub p) = j p) ∧ ∀ a t, g (A.wire a t) = e a t := by
  let u : C(Vx A, Z) :=
    ⟨Sum.elim (pack s) j, (pack s).continuous.sumElim continuous_of_discreteTopology⟩
  let v := pack e; let u' : TopCat.of (Vx A) ⟶ TopCat.of Z := TopCat.ofHom u
  let v' : TopCat.of (lines A) ⟶ TopCat.of Z := TopCat.ofHom v
  have comp : onV A ≫ u' = onE A ≫ v' := by
    apply TopCat.ext; rintro ⟨b, a⟩; cases b
    · exact (h a).1.symm
    · exact (h a).2.symm
  let g := (pushout.desc u' v' comp).hom
  have hs (i : Fin n) (x : S) : g (A.piece i x) = s i x :=
    ConcreteCategory.congr_hom (pushout.inl_desc u' v' comp) (Sum.inl (i, x))
  have hj (p : A.Junction) : g (A.hub p) = j p :=
    ConcreteCategory.congr_hom (pushout.inl_desc u' v' comp) (Sum.inr p)
  have he (a : A.Flag) (t : I) : g (A.wire a t) = e a t :=
    ConcreteCategory.congr_hom (pushout.inr_desc u' v' comp) (a, t)
  refine ⟨g, ⟨hs, hj, he⟩, ?_⟩; intro r k; apply ContinuousMap.ext; intro p
  rcases A.cases_point p with ⟨i, x, rfl⟩ | ⟨j, rfl⟩ | ⟨e, t, rfl⟩
  · exact (k.1 i x).trans (hs i x).symm
  · exact (k.2.1 j).trans (hj j).symm
  · exact (k.2.2 e t).trans (he e t).symm

private lemma collapse_data :
    ∃! g : C(A.realization, X),
      (∀ i x, g (A.piece i x) = A.sheet i x) ∧
        (∀ p, g (A.hub p) = p.val) ∧ ∀ e t, g (A.wire e t) = e.val.2.val :=
  A.assemble A.sheet Subtype.val (fun e ↦ ContinuousMap.const I e.val.2.val)
    (fun a ↦ ⟨(A.at_mark a).symm, rfl⟩)

/-- **The collapse map.**
The continuous map from the incidence realization to `X` that sends the copy of sphere `i` by
sheet `i`, the hub of a junction to that junction, and each incidence interval to its
junction. -/
def collapse : C(A.realization, X) :=
  A.collapse_data.choose

/-- **The collapse map on a copied sphere.**
The collapse map sends the point `x` of the copy of sphere `i` to `sheet i x`. -/
lemma collapse_sheet (i : Fin n) (x : S) : A.collapse (A.piece i x) = A.sheet i x :=
  A.collapse_data.choose_spec.1.1 i x

/-- **The collapse map on a hub.**
The collapse map sends the hub of a junction to that junction. -/
lemma collapse_hub (p : A.Junction) : A.collapse (A.hub p) = p.val :=
  A.collapse_data.choose_spec.1.2.1 p

/-- **The collapse map on an incidence interval.**
The collapse map sends every point of the interval of an incidence `(i, p)` to `p`. -/
lemma collapse_wire (e : A.Flag) (t : I) : A.collapse (A.wire e t) = e.val.2.val :=
  A.collapse_data.choose_spec.1.2.2 e t

private abbrev Branch (i : Fin n) :=
  { a : A.Flag // a.val.1 = i }

private lemma moving (i : Fin n) :
    ∃ H : C(I × S, A.realization),
      (∀ x, H (0, x) = A.piece i x) ∧
        ∀ (e : Branch A i) t, H (t, A.mark e.val) = A.wire e.val (delay t) := by
  let m (a : Branch A i) : S := A.mark a.val
  have hm : Injective m := fun a b e ↦
    Subtype.ext (A.marks_distinct (a.property.trans b.property.symm) e)
  obtain ⟨H, h0, h⟩ :=
    tracks m hm (A.piece i) (fun a ↦ A.wire a.val)
      (by intro a; rw [(A.wire_ends a.val).1, a.property])
  exact ⟨H, h0, fun a t ↦ h t a⟩

private def travel (i : Fin n) : C(I × S, A.realization) :=
  (moving A i).choose

private lemma travel0 (i : Fin n) (x : S) : travel A i (0, x) = A.piece i x :=
  (moving A i).choose_spec.1 x

private lemma travel_mark (e : A.Flag) (t : I) :
    travel A e.val.1 (t, A.mark e) = A.wire e (delay t) :=
  (moving A e.val.1).choose_spec.2 ⟨e, rfl⟩ t

private def last (i : Fin n) : C(S, A.realization) :=
  (travel A i).comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩

private lemma last_mark (e : A.Flag) : last A e.val.1 (A.mark e) = A.hub e.val.2 := by
  change travel A _ (1, A.mark e) = _; rw [travel_mark, delay1, (A.wire_ends e).2]

/-- **Open incidence intervals are disjoint and avoid the rest.**
For a time $t$ other than $0$ and $1$, the point at time $t$ on an incidence interval lies on
no copied sphere and is no hub, and it equals the point at time $s$ on an incidence interval
exactly when the two incidences are equal and $s=t$. -/
lemma open_wire (e : A.Flag) (t : I) (ht : t ≠ 0 ∧ t ≠ 1) :
    (∀ (i : Fin n) (z : S), A.wire e t ≠ A.piece i z) ∧
      (∀ p : A.Junction, A.wire e t ≠ A.hub p) ∧
      ∀ (a : A.Flag) (s : I), A.wire e t = A.wire a s ↔ e = a ∧ t = s := by
  let sq := (IsPushout.of_hasPushout (onV A) (onE A)).map (forget TopCat)
  have outside : (e, t) ∉ range (onE A) := by
    rintro ⟨⟨b, a⟩, h⟩
    have time := congrArg Prod.snd h
    cases b
    · exact ht.1 time.symm
    · exact ht.2 time.symm
  have sep (v : Vx A) : verts A v ≠ A.wire e t :=
    Types.pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit sq.isColimit outside
  refine ⟨fun i z ↦ (sep (.inl (i, z))).symm, fun p ↦ (sep (.inr p)).symm, ?_⟩
  intro a s; constructor
  · intro h
    have eq : (e, t) = (a, s) :=
      Types.pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit sq.isColimit outside h
    exact Prod.mk.inj eq
  · rintro ⟨rfl, rfl⟩; rfl

/-- **The intervals over a junction of a finite sphere union.**

In the incidence realization of a union of finitely many embedded two-spheres with pairwise
intersections of at most one point, the map back to the union sends each copied sphere by its
embedding and each incidence interval to its junction. The inverse image of a shared point $p$
is exactly the union of the closed incidence intervals ending at the hub for $p$.

Source: Derived toward A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 21, printed p. 19. -/
lemma junction_fiber (p : A.Junction) : A.collapse ⁻¹' {p.val} =
    ⋃ e : {a : A.Flag // a.val.2 = p}, range (A.wire e.val) := by
  ext z; constructor
  · intro h; change A.collapse z = p.val at h
    apply mem_iUnion.mpr
    rcases A.cases_point z with ⟨i, x, rfl⟩ | ⟨j, rfl⟩ | ⟨a, t, rfl⟩
    · rw [collapse_sheet] at h
      let e : A.Flag := ⟨(i, p), x, h⟩
      have eq : A.mark e = x := (A.embedding i).injective ((A.at_mark e).trans h.symm)
      exact ⟨⟨e, rfl⟩, 0, (A.wire_ends e).1.trans (congrArg (A.piece i) eq)⟩
    · rw [collapse_hub] at h
      obtain ⟨i, _, _, hi, _⟩ := p.property
      let e : A.Flag := ⟨(i, p), hi⟩
      exact ⟨⟨e, rfl⟩, 1, (A.wire_ends e).2.trans (congrArg A.hub (Subtype.ext h.symm))⟩
    · rw [collapse_wire] at h
      exact ⟨⟨a, Subtype.ext h⟩, t, rfl⟩
  · intro h; obtain ⟨⟨a, eq⟩, t, rfl⟩ := mem_iUnion.mp h
    exact (A.collapse_wire a t).trans (congrArg Subtype.val eq)

/-- **The fiber over a point that is no junction.**
If `sheet i x` is not a junction, its inverse image under the collapse map is the single point
`x` of the copy of sphere `i`. -/
lemma ordinary_fiber (i : Fin n) (x : S) (h : ∀ p : A.Junction, p.val ≠ A.sheet i x) :
    A.collapse ⁻¹' {A.sheet i x} = {A.piece i x} := by
  ext z; constructor
  · intro e; change A.collapse z = A.sheet i x at e
    rcases A.cases_point z with ⟨j, y, rfl⟩ | ⟨p, rfl⟩ | ⟨a, t, rfl⟩
    · rw [collapse_sheet] at e
      by_cases eq : i = j
      · subst j; exact congrArg (A.piece i) ((A.embedding i).injective e)
      · exact (h ⟨A.sheet i x, i, j, eq, ⟨x, rfl⟩, ⟨y, e⟩⟩ rfl).elim
    · exact (h p ((A.collapse_hub p).symm.trans e)).elim
    · exact (h a.val.2 ((A.collapse_wire a t).symm.trans e)).elim
  · rintro rfl; exact A.collapse_sheet i x

variable [T2Space X]

private def fromUnion : C(X, A.realization) :=
  (A.glue_maps (last A)
      (fun a b h ↦
        (last_mark A a).trans ((congrArg A.hub h).trans (last_mark A b).symm))).choose

private lemma from_sheet (i : Fin n) (x : S) : fromUnion A (A.sheet i x) = last A i x :=
  (A.glue_maps (last A)
          (fun a b h ↦
            (last_mark A a).trans
              ((congrArg A.hub h).trans (last_mark A b).symm))).choose_spec.1
    i x

private lemma junction_inverse (p : A.Junction) : fromUnion A p.val = A.hub p := by
  obtain ⟨i, _, _, hi, _⟩ := p.property; let e : A.Flag := ⟨(i, p), hi⟩
  rw [← show A.sheet i (A.mark e) = p.val from A.at_mark e, from_sheet]
  exact last_mark A e

private def takeTime {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z]
    (f : C(I × U, Z)) : C(U, C(I, Z)) :=
  (f.comp ContinuousMap.prodSwap).curry

-- After projection the marked tracks are constant, so they descend through the actual union.
private lemma old_motion :
    (ContinuousMap.id X).Homotopic (A.collapse.comp (fromUnion A)) := by
  let g (i : Fin n) : C(S, C(I, X)) := takeTime (A.collapse.comp (travel A i))
  have h (a b : A.Flag) (eq : a.val.2 = b.val.2) :
    g a.val.1 (A.mark a) = g b.val.1 (A.mark b) := by
    apply ContinuousMap.ext; intro t
    change
      A.collapse (travel A a.val.1 (t, A.mark a)) =
        A.collapse (travel A b.val.1 (t, A.mark b))
    rw [travel_mark, travel_mark, collapse_wire, collapse_wire, eq]
  obtain ⟨G, hG, _⟩ := A.glue_maps g h
  refine
    ⟨{ toContinuousMap := G.uncurry.comp ContinuousMap.prodSwap, map_zero_left := ?_,
        map_one_left := ?_ }⟩
  · intro x; obtain ⟨i, s, rfl⟩ := A.covers x; change G (A.sheet i s) 0 = _; rw [hG]
    change A.collapse (travel A i (0, s)) = _; rw [travel0, collapse_sheet]; rfl
  · intro x; obtain ⟨i, s, rfl⟩ := A.covers x
    change G (A.sheet i s) 1 = A.collapse (fromUnion A (A.sheet i s))
    rw [hG, from_sheet]; rfl

-- On a wire the sphere-side endpoint follows delay(t) and the hub-side endpoint stays at one.
private def stretch : C(I × I, I) :=
  ⟨fun p ↦ Set.Icc.convexComb p.2 1 (delay p.1),
    Set.Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk
        (continuous_const.prodMk (delay.continuous.comp continuous_fst)))⟩

private lemma stretch_start (s : I) : stretch (0, s) = s := by
  change Set.Icc.convexComb s 1 (delay 0) = s; rw [delay0]; simp

private lemma stretch_stop (s : I) : stretch (1, s) = 1 := by
  change Set.Icc.convexComb s 1 (delay 1) = 1; rw [delay1]; simp

private lemma stretch_lo (t : I) : stretch (t, 0) = delay t := by
  apply Subtype.ext
  change (1 - (delay t).val) * 0 + (delay t).val * 1 = (delay t).val; ring

private lemma stretch_hi (t : I) : stretch (t, 1) = 1 := by
  change Set.Icc.convexComb 1 1 (delay t) = 1; simp

private lemma new_motion :
    (ContinuousMap.id A.realization).Homotopic ((fromUnion A).comp A.collapse) := by
  let s (i : Fin n) := takeTime (travel A i)
  let e (a : A.Flag) := takeTime ((A.wire a).comp stretch)
  let j (p : A.Junction) := ContinuousMap.const I (A.hub p)
  have h (a : A.Flag) : e a 0 = s a.val.1 (A.mark a) ∧ e a 1 = j a.val.2 := by
    constructor <;> apply ContinuousMap.ext <;> intro t
    · change A.wire a (stretch (t, 0)) = travel A _ (t, A.mark a)
      rw [stretch_lo, travel_mark]
    · change A.wire a (stretch (t, 1)) = A.hub a.val.2
      rw [stretch_hi, (A.wire_ends a).2]
  obtain ⟨G, ⟨gs, gj, ge⟩, _⟩ := A.assemble s j e h
  refine
    ⟨{ toContinuousMap := G.uncurry.comp ContinuousMap.prodSwap, map_zero_left := ?_,
        map_one_left := ?_ }⟩
  · intro z; rcases A.cases_point z with ⟨i, x, rfl⟩ | ⟨p, rfl⟩ | ⟨a, t, rfl⟩
    · change G (A.piece i x) 0 = _; rw [gs]; exact travel0 ..
    · change G (A.hub p) 0 = _; rw [gj]; rfl
    · change G (A.wire a t) 0 = _; rw [ge]; change A.wire a (stretch (0, t)) = _
      rw [stretch_start]; rfl
  · intro z; rcases A.cases_point z with ⟨i, x, rfl⟩ | ⟨p, rfl⟩ | ⟨a, t, rfl⟩
    · change G (A.piece i x) 1 = fromUnion A (A.collapse (A.piece i x))
      rw [gs, collapse_sheet, from_sheet]; rfl
    · change G (A.hub p) 1 = fromUnion A (A.collapse (A.hub p))
      rw [gj, collapse_hub, junction_inverse]; rfl
    · change G (A.wire a t) 1 = fromUnion A (A.collapse (A.wire a t))
      rw [ge, collapse_wire, junction_inverse]
      change A.wire a (stretch (1, t)) = A.hub a.val.2
      rw [stretch_stop, (A.wire_ends a).2]

open ContinuousMap in
/-- **The collapse map as a homotopy equivalence.**
For Hausdorff `X`, a homotopy equivalence from the incidence realization to `X` whose forward
map is the collapse map and whose inverse sends each junction to its hub. -/
def equivalence : A.realization ≃ₕ X :=
  ⟨A.collapse, fromUnion A, A.new_motion.symm, A.old_motion.symm⟩

/-- **The forward map of `equivalence` is the collapse map.** -/
lemma equiv_forward (p : A.realization) : A.equivalence p = A.collapse p := by
  unfold equivalence; rfl

/-- **The inverse of `equivalence` sends each junction to its hub.** -/
lemma equiv_hub (p : A.Junction) : A.equivalence.symm p.val = A.hub p :=
  junction_inverse ..

open ContinuousMap in
/-- **Replacing point identifications between spheres by incidence intervals.**

Let $X$ be a Hausdorff space covered by finitely many embedded two-spheres, any two of which
intersect in at most one point. Keep a separate copy of each sphere, add one hub for each
distinct shared point, and join that hub by one interval to its marked preimage on each
incident sphere. Collapsing every such interval to its shared point and using the original
sphere embeddings defines a homotopy equivalence from this realization to $X$. Its inverse can
be chosen to send each shared point to its hub.

Source: Derived toward A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
Chapter 0, Exercise 21, printed p. 19. -/
lemma incidence_equivalence : ∃ e : A.realization ≃ₕ X,
    (∀ z, e z = A.collapse z) ∧ ∀ p : A.Junction, e.symm p.val = A.hub p :=
  ⟨A.equivalence, A.equiv_forward, A.equiv_hub⟩

end Family

end PointGluedSpheres
