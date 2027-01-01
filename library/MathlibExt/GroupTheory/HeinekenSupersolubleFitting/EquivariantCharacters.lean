/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.OrbitEigen
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakAmbient
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectAction

/-!
# Equivariant coordinates for the central quotient
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key
open Remak (base pr)
open Subgroup hiding commutator
open scoped commutatorElement IsMulCommutative
variable {G : Type*} [Group G]

/-- Coordinates for the image of `Y` modulo the derived center, with an operator in which
commutators of fourth-power eigenvectors are central. -/
structure Test (Y : Subgroup G) (g : G) where
  /-- The coordinate group. -/
  L : Type
  /-- Multiplication, identity and inverse on the coordinate group. -/
  group : Group L
  /-- The homomorphism realizing the coordinates in the ambient quotient. -/
  f : L →* base G
  /-- The coordinate homomorphism is injective. -/
  inj : Function.Injective f
  /-- Its range is the image of `Y`. -/
  image : f.range = Y.map pr
  /-- The coordinate automorphism representing the group operator. -/
  a : MulAut L
  /-- The coordinate homomorphism intertwines the operator with ambient conjugation. -/
  intertwine : ∀ x, f (a x) = MulAut.conj (pr g) (f x)
  /-- The coordinate group has exponent dividing eleven. -/
  exp : ∀ x : L, x ^ 11 = 1
  /-- Two fourth-power eigenvectors modulo the commutator subgroup have central commutator. -/
  test : ∀ x y : L, eigen a x → eigen a y → ⁅x, y⁆ ∈ center L

private theorem one_block {D W U : Subgroup G} [D.Normal] (dR : D ≤ Key.R G) (hw :
    Nonempty (W ≃* P))
    (hu : U ≤ J G) (hd : D = W ⊔ U) (hdis : Disjoint W U) (hz : innerCenter D = J G)
    (g : G) (hg : g ^ 5 = 1) : Nonempty (Test D g) := by
  have habU : IsMulCommutative U :=
    ⟨⟨fun x y => Subtype.ext (mem_centralizer_iff.mp (hu y.property).2 x.val (hu x.property).1)⟩⟩
  have wD : W ≤ D := hd ▸ le_sup_left
  let e := Select.identify hw.some (fun w h _ h' => mem_centralizer_iff.mp
    (hu h').2 w (dR (wD h))) hdis hd
  let t := toPQ.comp ((MonoidHom.fst P U).comp e.toMonoidHom)
  let p := pr.comp D.subtype
  have ht : Function.Surjective t :=
    (QuotientGroup.mk'_surjective _).comp (Prod.fst_surjective.comp e.surjective)
  have hk : t.ker = p.ker := by
    ext x; change toPQ (e x).1 = 1 ↔ pr x.val = 1
    rw [show (pr x.val = 1) ↔ x.val ∈ J G from QuotientGroup.eq_one_iff _, ← hz]
    constructor
    · intro h
      have hc : e x ∈ center (P × U) := by rw [Subgroup.center_prod]; exact
        ⟨(QuotientGroup.eq_one_iff _).mp h, mem_center_iff.mpr fun u => mul_comm u _⟩
      exact ⟨x.property, mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val (e.injective
        ((map_mul e _ _).trans ((mem_center_iff.mp hc (e ⟨y, hy⟩)).trans (map_mul e _ _).symm)))⟩
    · rintro ⟨_, hx⟩
      have h : x ∈ center D := mem_center_iff.mpr fun y =>
        Subtype.ext (mem_centralizer_iff.mp hx y y.property)
      have hh : e x ∈ center (P × U) := (map_center_eq e) ▸ mem_map_of_mem e.toMonoidHom h
      rw [Subgroup.center_prod] at hh; exact (QuotientGroup.eq_one_iff _).mpr hh.1
  let f := t.liftOfSurjective ht ⟨p, hk.le⟩
  have hf (x : D) : f (t x) = p x := t.liftOfRightInverse_comp_apply _ _ _ x
  have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr (by
    intro v hv; obtain ⟨x, rfl⟩ := ht v; rw [hf] at hv; exact hk.ge (show x ∈ p.ker from hv))
  have hr : f.range = D.map pr := by
    have hcomp : f.comp t = p := MonoidHom.ext hf
    have h := congrArg MonoidHom.range hcomp
    rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr ht, Subgroup.map_top,
      show p.range = D.map pr from
      (MonoidHom.range_comp pr D.subtype).trans (by rw [range_subtype])] at h
  let b := (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := D))
  let a := induced.comp b
  have he (x : D) : a g (t x) = t (MulAut.conjNormal g x) := by
    have hh := ((projected_aut (b g)).choose_spec (e x)).symm
    change a g (t x) = toPQ (e (MulAut.conjNormal g (e.symm (e x)))).1 at hh
    rwa [e.symm_apply_apply] at hh
  refine ⟨⟨PQ, inferInstance, f, hinj, hr, a g, ?_, Remak.center_exp,
    same_eigen _ ⟨(projected_aut (b g)).choose, rfl⟩
    (by rw [← map_pow, hg, map_one])⟩⟩
  intro v; obtain ⟨x, rfl⟩ := ht v; rw [he, hf, hf]
  change pr (g * x.val * g⁻¹) = pr g * pr x.val * (pr g)⁻¹
  rw [map_mul, map_mul, map_inv]

private theorem combine {Y D : Subgroup G} {g : G} (t : Test D g) (s : Test Y g)
    (hd : D ⊓ Y = J G) (hc : ⁅D, Y⁆ ≤ J G) : Nonempty (Test (D ⊔ Y) g) := by
  let instT := t.group
  let instS := s.group
  have comm : ⁅D.map pr, Y.map pr⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact hc
  have hcom (x : t.L) (y : s.L) : Commute (t.f x) (s.f y) := (commuting_iff.mpr comm) _
    (t.image ▸ (show t.f x ∈ t.f.range from ⟨_,
      rfl⟩)) _ (s.image ▸ (show s.f y ∈ s.f.range from ⟨_, rfl⟩))
  let f := t.f.noncommCoprod s.f hcom
  have hdis : Disjoint (D.map pr) (Y.map pr) := by
    rw [disjoint_iff_inf_le]; rintro _ ⟨⟨d, hD, rfl⟩, ⟨y, hY, he⟩⟩
    have hy : d ∈ (Y.map pr).comap pr := ⟨y, hY, he⟩
    rw [comap_map_eq_self ((QuotientGroup.ker_mk' _).le.trans
      (hd.symm.trans_le inf_le_right))] at hy
    exact (QuotientGroup.eq_one_iff _).mpr (hd ▸ (show d ∈ D ⊓ Y from ⟨hD, hy⟩))
  let a := t.a.prodCongr s.a
  have hi := (MonoidHom.noncommCoprod_injective _ _ hcom).mpr ⟨t.inj, s.inj,
    by rw [t.image, s.image]; exact hdis⟩
  refine ⟨⟨t.L × s.L, inferInstance, f, hi, ?_, a, ?_, fun x => Prod.ext (t.exp x.1)
    (s.exp x.2), ?_⟩⟩
  · exact (MonoidHom.noncommCoprod_range _ _ hcom).trans (by rw [t.image, s.image,
      Subgroup.map_sup])
  · rintro ⟨x, y⟩; change t.f (t.a x) * s.f (s.a y) = MulAut.conj (pr g) (t.f x * s.f y)
    rw [t.intertwine, s.intertwine, map_mul]
  · intro x y hx hy
    have hr : _root_.commutator (t.L × s.L) = (_root_.commutator t.L).prod
      (_root_.commutator s.L) := by
      simpa only [commutator_def, top_prod_top] using commutator_prod_prod (⊤ :
        Subgroup t.L) ⊤ (⊤ : Subgroup s.L) ⊤
    unfold eigen at hx hy; rw [hr] at hx hy
    rw [Subgroup.center_prod]; exact ⟨t.test _ _ hx.1 hy.1, s.test _ _ hx.2 hy.2⟩

private theorem accum (g : G) (hg : g ^ 5 = 1) {Y C : Subgroup G} (h : Factors G Y C) :
    Y ≤ Key.R G ∧ (innerCenter Y ⊓ ⁅Y, Y⁆ ≤ J G → Nonempty (Test Y g)) := by
  induction h with
  | start =>
    refine ⟨inf_le_left, fun _ => ⟨⟨PUnit, inferInstance, 1,
      Function.injective_of_subsingleton _, ?_, 1, ?_,
      fun _ => Subsingleton.elim _ _, fun _ _ _ _ => mem_center_iff.mpr (fun _ =>
        Subsingleton.elim _ _)⟩⟩⟩
    · simp [pr, QuotientGroup.map_mk'_self]
    · intro x; simp
  | @append Y C D W U _ hn jD dR hw hu hD hdis hd hc _ ih =>
    refine ⟨sup_le dR ih.1, fun ha => ?_⟩
    have hZ : innerCenter D = J G := (local_center hD dR hu hw (subanchor ha dR hc)).antisymm
      (le_inf jD (inf_le_right.trans (Set.centralizer_subset dR)))
    exact combine (one_block dR hw hu hD hdis hZ g hg).some (ih.2
      (subanchor (sup_comm D Y ▸ ha) ih.1 ((commutator_comm Y D).trans_le hc))).some hd hc

/-- Each operator of order dividing five in a key group admits such coordinates on its derived
central quotient. -/
theorem equivariant_test (h : Member G) (g : G) (hg : g ^ 5 = 1) : Nonempty (Test (Key.R G) g) :=
  (accum g hg h.factors).2 inf_le_left

end HeinekenWitness.Orbit
