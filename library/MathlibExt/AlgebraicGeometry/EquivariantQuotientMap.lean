/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicEquivariantChowModels

/-!
# The morphism of quotient stacks induced by an equivariant map

Postcompose in the groupoid of torsors, then transport back along the target presentation.
The reindexing comparison identifies two pullbacks of the same torsor. Uniqueness over both
projections gives naturality and the identity and composition laws.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace WantedExt.AlgebraicGeometry.EquivariantCharacterSources

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GroupTorsorGeometry AlgebraicWeightBundleModels AlgebraicEquivariantChowModels
open StackCycleGeometry

variable {X Y T V U : Over base} [actX : ModObj Gm X] [actY : ModObj Gm Y]

-- Two equivariant cartesian arrows to the same point determine a quotient isomorphism.
private theorem compare_pullbacks {P D : QuotientObject Gm Y V} {Z : QuotientObject Gm Y T}
    {a : V ⟶ T} (u : P.torsor.total ⟶ Z.torsor.total) (v : D.torsor.total ⟶ Z.torsor.total)
    (hu : IsPullback u P.torsor.projection Z.torsor.projection a)
    (hv : IsPullback v D.torsor.projection Z.torsor.projection a)
    (eu : IsModHom Gm u) (ev : IsModHom Gm v)
    (tu : u ≫ Z.map = P.map) (tv : v ≫ Z.map = D.map) :
    ∃ i : P ⟶ D, i.iso.hom ≫ v = u := by
  let e := hu.isoIsPullback _ _ hv
  have h₁ : e.hom ≫ v = u := hu.isoIsPullback_hom_fst _ _ hv
  have h₂ : e.hom ≫ D.torsor.projection = P.torsor.projection :=
    hu.isoIsPullback_hom_snd _ _ hv
  refine ⟨⟨e, h₂, ?_, ?_⟩, h₁⟩
  · apply hv.hom_ext
    · rw [Category.assoc, h₁, eu.smul_hom, Category.assoc, ev.smul_hom, ← Category.assoc]
      change (Gm ◁ u) ≫ γ[Gm,Z.torsor.total] =
        ((Gm ◁ e.hom) ≫ (Gm ◁ v)) ≫ γ[Gm,Z.torsor.total]
      rw [← whiskerLeft_comp, h₁]
    · rw [Category.assoc, h₂, P.torsor.invariant, Category.assoc, D.torsor.invariant,
        ← Category.assoc, whiskerLeft_snd, Category.assoc, h₂]
  · rw [← tv, ← Category.assoc, h₁, tu]

variable (Q : EquivariantSource X)

private abbrev point (x : Q.quotient.stack.Fibre T) := (Q.quotient.fibre T).functor.obj x

private def arrow {x y : Q.quotient.stack.Fibre T} (h : x ⟶ y) :
    (point Q x).torsor.total ⟶ (point Q y).torsor.total :=
  ((Q.quotient.fibre T).functor.map h).iso.hom

private lemma arrow_comp {x y z : Q.quotient.stack.Fibre T} (h : x ⟶ y) (k : y ⟶ z) :
    arrow Q (h ≫ k) = arrow Q h ≫ arrow Q k := by
  unfold arrow
  rw [Functor.map_comp]
  rfl

private lemma arrow_ext {x y : Q.quotient.stack.Fibre V} {h k : x ⟶ y}
    {Z : Over base} {p : (point Q y).torsor.total ⟶ Z} {t : Z ⟶ T} {a : V ⟶ T}
    (hp : IsPullback p (point Q y).torsor.projection t a)
    (w : arrow Q h ≫ p = arrow Q k ≫ p) : h = k := by
  apply (Q.quotient.fibre V).functor.map_injective
  apply QuotientIso.ext
  exact hp.hom_ext w (((Q.quotient.fibre V).functor.map h).over.trans
    ((Q.quotient.fibre V).functor.map k).over.symm)

-- The composite used on both sides of `EquivariantMap.reindex`: from the torsor of
-- the restricted point to the original torsor, via the presentation's chosen pullback.
private def back (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    (point Q ((pull Q.quotient.stack a).obj x)).torsor.total ⟶ (point Q x).torsor.total :=
  (Q.quotient.restriction a x).iso.hom ≫ (Q.quotient.reindex a x).original Gm

private lemma back_square (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    IsPullback (back Q a x) (point Q ((pull Q.quotient.stack a).obj x)).torsor.projection
      (point Q x).torsor.projection a := by
  let r := Q.quotient.reindex a x
  let i := Q.quotient.restriction a x
  refine IsPullback.of_iso_pullback ⟨?_⟩ (i.iso ≪≫ r.comparison) ?_ ?_
  · change (i.iso.hom ≫ r.original Gm) ≫ _ = _
    rw [Category.assoc, r.square, ← Category.assoc]
    exact congrArg (· ≫ a) i.over
  · exact Category.assoc _ _ _
  · rw [Iso.trans_hom, Category.assoc, r.projection]
    exact i.over

private lemma back_equivariant (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    IsModHom Gm (back Q a x) := by
  constructor
  rw [back, ← Category.assoc, (Q.quotient.restriction a x).equivariant, Category.assoc]
  change _ ≫ γ[Gm,(Q.quotient.reindex a x).torsor.total] ≫ _ = _
  rw [show γ[Gm,(Q.quotient.reindex a x).torsor.total] ≫
        (Q.quotient.reindex a x).original Gm = _ from (Q.quotient.reindex a x).action,
    ← Category.assoc, ← whiskerLeft_comp]
  rfl

private lemma back_target (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    back Q a x ≫ (point Q x).map = (point Q ((pull Q.quotient.stack a).obj x)).map := by
  rw [back, Category.assoc]
  exact (Q.quotient.restriction a x).target

private lemma back_naturality (a : V ⟶ T) {x y : Q.quotient.stack.Fibre T} (h : x ⟶ y) :
    arrow Q ((pull Q.quotient.stack a).map h) ≫ back Q a y = back Q a x ≫ arrow Q h := by
  rw [back, back, Category.assoc]
  exact Q.quotient.arrow_naturality a h

private abbrev unitAt (x : Q.quotient.stack.Fibre T) : (pull Q.quotient.stack (𝟙 T)).obj x ⟶ x :=
  (Cat.Hom.toNatIso (Q.quotient.stack.toPseudofunctor.mapId (.mk (op T)))).hom.app x

private abbrev compAt (a : V ⟶ T) (b : U ⟶ V) (x : Q.quotient.stack.Fibre T) :
    (pull Q.quotient.stack (b ≫ a)).obj x ⟶
      (pull Q.quotient.stack b).obj ((pull Q.quotient.stack a).obj x) :=
  (Cat.Hom.toNatIso (Q.quotient.stack.toPseudofunctor.mapComp a.op.toLoc b.op.toLoc)).hom.app x

private lemma back_comp (a : V ⟶ T) (b : U ⟶ V) (x : Q.quotient.stack.Fibre T) :
    arrow Q (compAt Q a b x) ≫ back Q b ((pull Q.quotient.stack a).obj x) ≫ back Q a x =
      back Q (b ≫ a) x := by
  unfold back
  rw [Category.assoc]
  exact (Q.quotient.composition_normalized a b x).symm

variable (R : EquivariantSource Y) (f : X ⟶ Y) (hf : γ[Gm,X] ≫ f = (Gm ◁ f) ≫ γ[Gm,Y])

private def onFibre (T : Over base) : Q.quotient.stack.Fibre T ⥤ R.quotient.stack.Fibre T :=
  (Q.quotient.fibre T).functor ⋙ quotientPointMap f hf T ⋙ (R.quotient.fibre T).inverse

private def fibreIso (T : Over base) :
    onFibre Q R f hf T ⋙ (R.quotient.fibre T).functor ≅
      (Q.quotient.fibre T).functor ⋙ quotientPointMap f hf T :=
  Functor.isoWhiskerLeft ((Q.quotient.fibre T).functor ⋙ quotientPointMap f hf T)
    (R.quotient.fibre T).counitIso ≪≫ Functor.rightUnitor _

private abbrev identify (x : Q.quotient.stack.Fibre T) := (fibreIso Q R f hf T).hom.app x

private lemma identify_naturality {x y : Q.quotient.stack.Fibre T} (h : x ⟶ y) :
    arrow R ((onFibre Q R f hf T).map h) ≫ (identify Q R f hf y).iso.hom =
      (identify Q R f hf x).iso.hom ≫ arrow Q h := by
  exact congrArg (fun i => i.iso.hom) ((fibreIso Q R f hf T).hom.naturality h)

-- Compare the two pullbacks after identifying the original torsors by the counit.
private lemma exists_lift (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    ∃ l : (onFibre Q R f hf V).obj ((pull Q.quotient.stack a).obj x) ⟶
        (pull R.quotient.stack a).obj ((onFibre Q R f hf T).obj x),
      arrow R l ≫ back R a ((onFibre Q R f hf T).obj x) ≫ (identify Q R f hf x).iso.hom =
        (identify Q R f hf ((pull Q.quotient.stack a).obj x)).iso.hom ≫ back Q a x := by
  let y := (onFibre Q R f hf T).obj x
  let x' := (pull Q.quotient.stack a).obj x
  let y' := (pull R.quotient.stack a).obj y
  let i := identify Q R f hf x
  let j := identify Q R f hf x'
  have hs : IsPullback (back R a y ≫ i.iso.hom) (point R y').torsor.projection
      (point Q x).torsor.projection a := by
    refine (back_square R a y).of_iso (Iso.refl _) i.iso (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans i.over.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have he : IsModHom Gm (back R a y ≫ i.iso.hom) := by
    have := back_equivariant R a y
    have : IsModHom Gm i.iso.hom := ⟨i.equivariant⟩
    infer_instance
  obtain ⟨k, hk⟩ := compare_pullbacks
    (P := (quotientPointMap f hf V).obj (point Q x')) (D := point R y')
    (Z := (quotientPointMap f hf T).obj (point Q x)) _ _
    (back_square Q a x) hs (back_equivariant Q a x) he
    ((Category.assoc (back Q a x) (point Q x).map f).symm.trans
      (congrArg (· ≫ f) (back_target Q a x)))
    (by
      rw [Category.assoc]
      exact (congrArg (back R a y ≫ ·) i.target).trans (back_target R a y))
  refine ⟨(R.quotient.fibre V).functor.preimage (j ≫ k), ?_⟩
  rw [arrow, Functor.map_preimage]
  change (j.iso.hom ≫ k.iso.hom) ≫ _ = _
  rw [Category.assoc, hk]

private def reindexHom (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :=
  (exists_lift Q R f hf a x).choose

private lemma reindexHom_back (a : V ⟶ T) (x : Q.quotient.stack.Fibre T) :
    arrow R (reindexHom Q R f hf a x) ≫ back R a ((onFibre Q R f hf T).obj x) ≫
      (identify Q R f hf x).iso.hom =
        (identify Q R f hf ((pull Q.quotient.stack a).obj x)).iso.hom ≫ back Q a x :=
  (exists_lift Q R f hf a x).choose_spec

attribute [reassoc] back_naturality back_comp identify_naturality reindexHom_back

private lemma reindex_naturality (a : V ⟶ T) {x y : Q.quotient.stack.Fibre T} (h : x ⟶ y) :
    (onFibre Q R f hf V).map ((pull Q.quotient.stack a).map h) ≫ reindexHom Q R f hf a y =
      reindexHom Q R f hf a x ≫ (pull R.quotient.stack a).map ((onFibre Q R f hf T).map h) := by
  apply arrow_ext R (back_square R a ((onFibre Q R f hf T).obj y))
  apply (cancel_mono (identify Q R f hf y).iso.hom).mp
  simp only [arrow_comp, Category.assoc]
  rw [reindexHom_back, identify_naturality_assoc, back_naturality, back_naturality_assoc,
    identify_naturality, reindexHom_back_assoc]

private def reindexIso (a : V ⟶ T) :
    pull Q.quotient.stack a ⋙ onFibre Q R f hf V ≅
      onFibre Q R f hf T ⋙ pull R.quotient.stack a :=
  NatIso.ofComponents (fun x => asIso (reindexHom Q R f hf a x))
    (fun h => reindex_naturality Q R f hf a h)

private lemma reindex_id (x : Q.quotient.stack.Fibre T) :
    reindexHom Q R f hf (𝟙 T) x ≫ unitAt R ((onFibre Q R f hf T).obj x) =
      (onFibre Q R f hf T).map (unitAt Q x) := by
  apply (R.quotient.fibre T).functor.map_injective
  apply QuotientIso.ext
  change arrow R (_ ≫ _) = arrow R _
  apply (cancel_mono (identify Q R f hf x).iso.hom).mp
  rw [arrow_comp, Category.assoc, identify_naturality]
  have hu (z : R.quotient.stack.Fibre T) : arrow R (unitAt R z) = back R (𝟙 T) z :=
    (R.quotient.identity_normalized T z).symm
  rw [hu, reindexHom_back]
  exact congrArg ((identify Q R f hf ((pull Q.quotient.stack (𝟙 T)).obj x)).iso.hom ≫ ·)
    (Q.quotient.identity_normalized T x)

private lemma reindex_comp (a : V ⟶ T) (b : U ⟶ V) (x : Q.quotient.stack.Fibre T) :
    reindexHom Q R f hf (b ≫ a) x ≫ compAt R a b ((onFibre Q R f hf T).obj x) =
      (onFibre Q R f hf U).map (compAt Q a b x) ≫
        reindexHom Q R f hf b ((pull Q.quotient.stack a).obj x) ≫
        (pull R.quotient.stack b).map (reindexHom Q R f hf a x) := by
  let y := (onFibre Q R f hf T).obj x
  apply arrow_ext R ((back_square R b ((pull R.quotient.stack a).obj y)).paste_horiz
    (back_square R a y))
  apply (cancel_mono (identify Q R f hf x).iso.hom).mp
  simp only [arrow_comp, Category.assoc]
  rw [back_comp_assoc, reindexHom_back, back_naturality_assoc, reindexHom_back,
    reindexHom_back_assoc, identify_naturality_assoc, back_comp]

private def quotientHom : StackHom Q.quotient.stack R.quotient.stack where
  app A := (onFibre Q R f hf A.as.unop).toCatHom
  naturality a := Cat.Hom.isoMk (reindexIso Q R f hf a.as.unop)
  naturality_naturality := by
    intro A B a b θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have : θ = 𝟙 a := Subsingleton.elim _ _
    rw [this]
    simp
  naturality_id A := by
    apply Cat.Hom₂.ext
    ext x
    let T := A.as.unop
    change reindexHom Q R f hf (𝟙 T) x ≫ unitAt R ((onFibre Q R f hf T).obj x) =
      (onFibre Q R f hf T).map (unitAt Q x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact reindex_id Q R f hf x
  naturality_comp {A B C} g h := by
    apply Cat.Hom₂.ext
    ext x
    let a := g.as.unop
    let b := h.as.unop
    change reindexHom Q R f hf (b ≫ a) x ≫ compAt R a b ((onFibre Q R f hf A.as.unop).obj x) =
      (onFibre Q R f hf C.as.unop).map (compAt Q a b x) ≫ 𝟙 _ ≫
        reindexHom Q R f hf b ((pull Q.quotient.stack a).obj x) ≫ 𝟙 _ ≫
        (pull R.quotient.stack b).map (reindexHom Q R f hf a x) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
    exact reindex_comp Q R f hf a b x

/-- The native quotient map is normalized on every torsor and every reindexing. -/
public def actual_equivariant_quotient_map {X Y : Over base} [ModObj Gm X] [ModObj Gm Y]
    (Q : EquivariantSource X) (R : EquivariantSource Y) (f : X ⟶ Y)
    (hf : γ[Gm,X] ≫ f = (Gm ◁ f) ≫ γ[Gm,Y]) :
    EquivariantMap Q R f hf where
  map := quotientHom Q R f hf
  fibre := fibreIso Q R f hf
  reindex a x := by
    have h := (reindexHom_back Q R f hf a x).symm
    unfold back at h
    rw [Category.assoc] at h
    exact h

end WantedExt.AlgebraicGeometry.EquivariantCharacterSources
