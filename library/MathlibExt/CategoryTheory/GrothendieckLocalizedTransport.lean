/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Localization.StructuredArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Comparing transports in a localized Grothendieck construction

Rectify arrows by transporting their terms to the final fibre. Test the
resulting vertical maps after applying a family of functors which inverts
the fibrewise weak equivalences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace MathlibExt.CategoryTheory.GrothendieckLocalizedTransport

open _root_.CategoryTheory _root_.CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Bicategory

universe u v w r s t

variable {B : Type u} [Category.{v} B] (F : LocallyDiscrete B ⥤ᵖ Cat.{r, w})
  (V : ∀ b : B, MorphismProperty (F.obj ⟨b⟩))

/-- A weak arrow is an isomorphism on the base and a weak map in the target fibre. -/
@[expose] public def weak : MorphismProperty (Grothendieck F) :=
  fun _ y f => IsIso f.base ∧ V y.base f.fiber

open _root_.CategoryTheory.Localization _root_.CategoryTheory.Bicategory

section Index

variable {I : Type*} (b : I → B) (c : B) {T : Type*} [Category* T]
  (K : ∀ i, (b i ⟶ c) → T)

-- Each test has one value for every arrow to the fixed base object `c`. Keeping both
-- indices and their equality explicit avoids transporting morphisms along associativity.
private structure Family (b : I → B) (c : B) (K : ∀ i, (b i ⟶ c) → T) where
  point : I

private structure Action (i j : Family b c K) where
  base : b i.point ⟶ b j.point
  act : ∀ (g : b j.point ⟶ c) (h : b i.point ⟶ c),
    base ≫ g = h → (K i.point h ⟶ K j.point g)

variable {b c K}

private lemma Action.ext {i j : Family b c K} (p q : Action b c K i j)
    (h : p.base = q.base)
    (e : ∀ g h hp hq, p.act g h hp = q.act g h hq) : p = q := by
  cases p; cases q
  dsimp at h
  subst h
  congr 1
  funext g h hp
  exact e g h hp hp

private def actionId (i : Family b c K) : Action b c K i i where
  base := 𝟙 _
  act g h e := eqToHom (by rw [← e, Category.id_comp])

private def actionComp {i j k : Family b c K} (p : Action b c K i j) (q : Action b c K j k) :
    Action b c K i k where
  base := p.base ≫ q.base
  act g h e := p.act (q.base ≫ g) h ((Category.assoc _ _ _).symm.trans e) ≫ q.act g _ rfl

private lemma actionComp_apply {i j k : Family b c K} (p : Action b c K i j)
    (q : Action b c K j k) {g h} (e : (actionComp p q).base ≫ g = h)
    (l : b j.point ⟶ c) (h₁ : p.base ≫ l = h) (h₂ : q.base ≫ g = l) :
    (actionComp p q).act g h e = p.act l h h₁ ≫ q.act g l h₂ := by
  subst l
  rfl

private instance familyCategory : Category (Family b c K) where
  Hom := Action b c K
  id := actionId
  comp := actionComp
  id_comp p := by
    apply Action.ext _ _ (Category.id_comp _)
    intro g h e e'
    rw [actionComp_apply _ _ _ h (Category.id_comp _) e']
    simp [actionId]
  comp_id p := by
    apply Action.ext _ _ (Category.comp_id _)
    intro g h e e'
    rw [actionComp_apply _ _ _ g e' (Category.id_comp _)]
    simp [actionId]
  assoc p q r := by
    apply Action.ext _ _ (Category.assoc _ _ _)
    intro g h e e'
    rw [actionComp_apply p (actionComp q r) _ (q.base ≫ r.base ≫ g)
      (by simpa [actionComp] using e') (Category.assoc _ _ _)]
    simp only [actionComp, Category.assoc]

end Index

section Action
variable {I : Type*} {b : I → B} {c : B} {T : Type*} [Category* T]
  {K : ∀ i, (b i ⟶ c) → T} {i j k : Family b c K}

private lemma act_comp (p : i ⟶ j) (q : j ⟶ k) {g h} (e : (p ≫ q).base ≫ g = h)
    (l : b j.point ⟶ c) (h₁ : p.base ≫ l = h) (h₂ : q.base ≫ g = l) :
    (p ≫ q).act g h e = p.act l h h₁ ≫ q.act g l h₂ :=
  actionComp_apply p q e l h₁ h₂

private lemma act_id (g : b i.point ⟶ c) (h : Action.base (𝟙 i) ≫ g = g) :
    Action.act (𝟙 i) g g h = 𝟙 (K i.point g) := rfl

private lemma act_eq (p q : i ⟶ j) (e : p = q) {g h} (hp : p.base ≫ g = h)
    (hq : q.base ≫ g = h) : p.act g h hp = q.act g h hq := by subst q; rfl

private lemma action_iso (p : i ⟶ j) [IsIso p.base]
    (hp : ∀ g h e, IsIso (p.act g h e)) : IsIso p := by
  let q : j ⟶ i :=
    { base := inv p.base
      act := fun g h e => inv (p.act h g (by rw [← e, IsIso.hom_inv_id_assoc])) }
  refine ⟨q, ?_, ?_⟩
  · apply Action.ext _ _ (IsIso.hom_inv_id p.base)
    intro g h e e'
    change 𝟙 _ ≫ g = h at e'
    rw [Category.id_comp] at e'
    subst e'
    rw [act_comp p q _ (inv p.base ≫ g) (IsIso.hom_inv_id_assoc _ _) rfl,
      act_id]
    exact IsIso.hom_inv_id _
  · apply Action.ext _ _ (IsIso.inv_hom_id p.base)
    intro g h e e'
    change 𝟙 _ ≫ g = h at e'
    rw [Category.id_comp] at e'
    subst e'
    rw [act_comp q p _ (p.base ≫ g) (IsIso.inv_hom_id_assoc _ _) rfl,
      act_id]
    exact IsIso.inv_hom_id _

private def forgetAction (b : I → B) (c : B) (K : ∀ i, (b i ⟶ c) → T) : Family b c K ⥤ B where
  obj i := b i.point
  map p := p.base
  map_id _ := rfl
  map_comp _ _ := rfl

end Action

section Push

variable {F} {x y z : Grothendieck F} {b : B}

private def push (x : Grothendieck F) (f : x.base ⟶ b) : Grothendieck F :=
  ⟨b, (F.map f.toLoc).toFunctor.obj x.fiber⟩

private def unit (x : Grothendieck F) (f : x.base ⟶ b) : x ⟶ push x f := ⟨f, 𝟙 _⟩

private def shift (a : x ⟶ y) (g : y.base ⟶ b) (h : x.base ⟶ b) (e : a.base ≫ g = h) :
    (push x h).fiber ⟶ (push y g).fiber := by
  subst h
  exact (a ≫ unit y g).fiber

private def vert {i j : F.obj ⟨b⟩} (a : i ⟶ j) :
    (⟨b, i⟩ : Grothendieck F) ⟶ ⟨b, j⟩ :=
  ⟨𝟙 b, (F.mapId ⟨b⟩).hom.toNatTrans.app i ≫ a⟩

private lemma comp_vert {j k : F.obj ⟨b⟩} (a : x ⟶ (⟨b, j⟩ : Grothendieck F)) (f : j ⟶ k) :
    a ≫ vert f = ⟨a.base, a.fiber ≫ f⟩ := by
  obtain ⟨_, h⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).mp (Category.comp_id a)
  apply Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _)
  simpa [vert] using congrArg (fun t => t ≫ f) h

private lemma unit_vert (x : Grothendieck F) (f : x.base ⟶ b) {y : F.obj ⟨b⟩}
    (a : (push x f).fiber ⟶ y) : unit x f ≫ vert a = ⟨f, a⟩ := by
  rw [comp_vert]
  change Pseudofunctor.Grothendieck.Hom.mk (X := x) (Y := ⟨b,y⟩) f (𝟙 _ ≫ a) = _
  rw [Category.id_comp]

private lemma shift_fac (a : x ⟶ y) (g : y.base ⟶ b) (h : x.base ⟶ b)
    (e : a.base ≫ g = h) : a ≫ unit y g = unit x h ≫ vert (shift a g h e) := by
  subst h
  rw [unit_vert]
  rfl

private lemma vert_comp {i j k : F.obj ⟨b⟩} (f : i ⟶ j) (g : j ⟶ k) :
    vert f ≫ vert g = vert (f ≫ g) := by
  rw [comp_vert]
  simp only [vert, Category.assoc]

private lemma vert_id (i : F.obj ⟨b⟩) : vert (𝟙 i) = 𝟙 _ := by
  unfold vert
  erw [Category.comp_id]
  rfl

private lemma unit_vert_inj (x : Grothendieck F) (f : x.base ⟶ b) {y : F.obj ⟨b⟩}
    {a a' : (push x f).fiber ⟶ y} (e : unit x f ≫ vert a = unit x f ≫ vert a') : a = a' := by
  rw [unit_vert, unit_vert] at e
  have h := Pseudofunctor.Grothendieck.Hom.congr e
  simpa using h

private lemma shift_id (x : Grothendieck F) (g : x.base ⟶ b) (e : 𝟙 x.base ≫ g = g) :
    shift (𝟙 x) g g e = 𝟙 _ := by
  apply unit_vert_inj x g
  erw [← shift_fac, vert_id (F := F) (b := b) (push x g).fiber, Category.id_comp, Category.comp_id]

private lemma shift_comp (a : x ⟶ y) (a' : y ⟶ z) (g : z.base ⟶ b) (h : x.base ⟶ b)
    (e : (a ≫ a').base ≫ g = h) (l : y.base ⟶ b) (e₁ : a.base ≫ l = h)
    (e₂ : a'.base ≫ g = l) :
    shift (a ≫ a') g h e = shift a l h e₁ ≫ shift a' g l e₂ := by
  apply unit_vert_inj x h
  rw [← shift_fac, ← vert_comp, ← Category.assoc (unit x h), ← shift_fac,
    Category.assoc, Category.assoc, ← shift_fac]

private lemma shift_unit (x : Grothendieck F) (f : x.base ⟶ b)
    (e : (unit x f).base ≫ 𝟙 b = f) : IsIso (shift (unit x f) (𝟙 b) f e) := by
  have h (a : x ⟶ (⟨b, (push x f).fiber⟩ : Grothendieck F)) (g : b ⟶ b)
      (k : x.base ⟶ b) (w : a.base ≫ g = k) (ha : IsIso a.fiber) : IsIso (shift a g k w) := by
    subst k
    change IsIso ((F.mapComp a.base.toLoc g.toLoc).hom.toNatTrans.app x.fiber ≫
      (F.map g.toLoc).toFunctor.map a.fiber ≫ 𝟙 _)
    infer_instance
  exact h _ _ _ e (inferInstanceAs (IsIso (𝟙 (push x f).fiber)))

private def pushedTest {T : Type*} [Category* T] (H : F.obj ⟨b⟩ ⥤ T) (x : Grothendieck F)
    (g : x.base ⟶ b) : T := H.obj (push x g).fiber

private def actions {T : Type*} [Category* T] (H : F.obj ⟨b⟩ ⥤ T) :
    Grothendieck F ⥤ Family (fun x : Grothendieck F => x.base) b (pushedTest H) where
  obj x := ⟨x⟩
  map a := { base := a.base, act := fun g h e => H.map (shift a g h e) }
  map_id x := by
    apply Action.ext
    · rfl
    intro g h e e'
    change 𝟙 _ ≫ g = h at e'
    rw [Category.id_comp] at e'
    subst e'
    change H.map (shift (𝟙 x) g g _) = 𝟙 _
    rw [shift_id, H.map_id]
  map_comp a a' := by
    apply Action.ext
    · rfl
    intro g h e e'
    change H.map (shift (a ≫ a') g h _) = H.map (shift a (a'.base ≫ g) h _) ≫
      H.map (shift a' g _ rfl)
    rw [← H.map_comp]
    exact congrArg H.map (shift_comp a a' g h e _ _ rfl)

end Push

section Rectification

variable {F} {V} {x y z : Grothendieck F} {b : B}
  (hcomp : ∀ (b : B) {x y z : F.obj ⟨b⟩} (l : x ⟶ y) (f : y ⟶ z),
    IsIso l → V b f → V b (l ≫ f))
  (hmap : ∀ {b c : B} (f : b ⟶ c) {x y : F.obj ⟨b⟩} (a : x ⟶ y),
    V b a → V c ((F.map f.toLoc).toFunctor.map a))

include hcomp hmap in
private lemma weak_shift (a : x ⟶ y) (ha : weak F V a)
    (g : y.base ⟶ b) (h : x.base ⟶ b) (e : a.base ≫ g = h) : V b (shift a g h e) := by
  subst h
  change V b ((F.mapComp a.base.toLoc g.toLoc).hom.toNatTrans.app x.fiber ≫
    (F.map g.toLoc).toFunctor.map a.fiber ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hcomp b _ _ (by infer_instance) (hmap g a.fiber ha.2)

include hcomp hmap in
private lemma actions_invert {T : Type*} [Category* T] (H : F.obj ⟨b⟩ ⥤ T)
    (hH : (V b).IsInvertedBy H) : (weak F V).IsInvertedBy (actions H) := by
  intro x y a ha
  have : IsIso ((actions H).map a).base := ha.1
  apply action_iso
  exact fun g h e => hH _ (weak_shift hcomp hmap a ha g h e)

private lemma base_inverts : (weak F V).IsInvertedBy (Pseudofunctor.Grothendieck.forget F) :=
  fun _ _ _ h => h.1

private abbrev proj (F : LocallyDiscrete B ⥤ᵖ Cat.{r, w})
    (V : ∀ b : B, MorphismProperty (F.obj ⟨b⟩)) :=
  Construction.lift (Pseudofunctor.Grothendieck.forget F) (base_inverts (V := V))

private lemma lift_q {A : Type*} [Category* A] {W : MorphismProperty A}
    {T : Type*} [Category* T] (H : A ⥤ T) (hH : W.IsInvertedBy H) {a b : A} (f : a ⟶ b) :
    (Construction.lift H hH).map (W.Q.map f) = H.map f := by
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
    Functor.congr_hom (Construction.fac H hH) f

private lemma proj_q (V : ∀ b : B, MorphismProperty (F.obj ⟨b⟩)) (a : x ⟶ y) :
    (proj F V).map ((weak F V).Q.map a) = a.base :=
  lift_q _ (base_inverts (V := V)) a

include hcomp hmap in
private lemma weak_vert_shift (a : x ⟶ y) (ha : weak F V a)
    (g : y.base ⟶ b) (h : x.base ⟶ b) (e : a.base ≫ g = h) :
    weak F V (vert (shift a g h e)) :=
  ⟨inferInstanceAs (IsIso (𝟙 b)),
    hcomp b _ _ (by infer_instance) (weak_shift hcomp hmap a ha g h e)⟩

private def rectified (z x : Grothendieck F) (a : (weak F V).Q.obj x ⟶ (weak F V).Q.obj z) :=
  ∃ (f : x.base ⟶ z.base) (k : (weak F V).Q.obj (push x f) ⟶ (weak F V).Q.obj z),
    (proj F V).map k = 𝟙 z.base ∧ (weak F V).Q.map (unit x f) ≫ k = a

include hcomp hmap in
private lemma rectify (a : (weak F V).Q.obj x ⟶ (weak F V).Q.obj z) :
    rectified z x a := by
  let W := weak F V
  let R := proj F V
  -- A zigzag ending at `z` factors through a single transport followed by a vertical map.
  -- Prepending a backwards weak arrow uses the inverse of its shifted vertical map.
  let P (g : CostructuredArrow W.Q (W.Q.obj z)) := rectified z g.left g.hom
  change P (CostructuredArrow.mk a)
  apply induction_costructuredArrow W.Q W P
  · let k : push z (𝟙 z.base) ⟶ z := vert ((F.mapId ⟨z.base⟩).hom.toNatTrans.app z.fiber)
    refine ⟨𝟙 z.base, W.Q.map k, proj_q V k, ?_⟩
    change W.Q.map (unit z (𝟙 z.base)) ≫ W.Q.map k = 𝟙 _
    rw [← W.Q.map_comp, ← W.Q.map_id z]
    exact congrArg W.Q.map (unit_vert z (𝟙 z.base) _)
  · intro i j u g hg
    obtain ⟨f, k, hk, h⟩ := hg
    let v : push i (u.base ≫ f) ⟶ push j f := vert (shift u f _ rfl)
    refine ⟨u.base ≫ f, W.Q.map v ≫ k, ?_, ?_⟩
    · rw [Functor.map_comp, proj_q V v, hk]
      exact Category.comp_id (𝟙 z.base)
    · change W.Q.map (unit i (u.base ≫ f)) ≫ W.Q.map v ≫ k = W.Q.map u ≫ g
      rw [← Category.assoc, ← W.Q.map_comp]
      unfold v
      rw [← shift_fac, W.Q.map_comp, Category.assoc]
      exact congrArg (W.Q.map u ≫ ·) h
  · intro i j w hw g hg
    obtain ⟨f, k, hk, h⟩ := hg
    have : IsIso w.base := hw.1
    let f' : j.base ⟶ z.base := inv w.base ≫ f
    have hwf : w.base ≫ f' = f := IsIso.hom_inv_id_assoc _ _
    let v : push i f ⟶ push j f' := vert (shift w f' f hwf)
    have hv : W v := weak_vert_shift hcomp hmap w hw f' f hwf
    have : IsIso (W.Q.map v) := W.Q_inverts v hv
    refine ⟨f', inv (W.Q.map v) ≫ k, ?_, ?_⟩
    · change R.map (inv (W.Q.map v) ≫ k) = 𝟙 z.base
      rw [R.map_comp, R.map_inv, hk]
      have eb : R.map (W.Q.map v) = 𝟙 z.base := proj_q V v
      erw [Category.comp_id]
      apply IsIso.inv_eq_of_hom_inv_id
      erw [Category.comp_id]
      exact eb
    · change W.Q.map (unit j f') ≫ inv (W.Q.map v) ≫ k = (isoOfHom W.Q W w hw).inv ≫ g
      rw [← cancel_epi (isoOfHom W.Q W w hw).hom, Iso.hom_inv_id_assoc, isoOfHom_hom,
        ← Category.assoc, ← W.Q.map_comp, shift_fac w f' f hwf, W.Q.map_comp]
      change (W.Q.map _ ≫ W.Q.map v) ≫ inv (W.Q.map v) ≫ k = g
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
      exact h

end Rectification

section Comparison

variable {F} {V} {x z : Grothendieck F}
  (hcomp : ∀ (b : B) {x y z : F.obj ⟨b⟩} (l : x ⟶ y) (f : y ⟶ z),
    IsIso l → V b f → V b (l ≫ f))
  (hmap : ∀ {b c : B} (f : b ⟶ c) {x y : F.obj ⟨b⟩} (a : x ⟶ y),
    V b a → V c ((F.map f.toLoc).toFunctor.map a))

private lemma mk_eq {A : Type*} [Category* A] {C : Type*} [Category* C]
    {L R : A ⥤ C} (e : L = R) {a b : A} (f : a ⟶ b) :
    ComposableArrows.mk₁ (L.map f) = ComposableArrows.mk₁ (R.map f) :=
  congrArg (fun U : A ⥤ C => ComposableArrows.mk₁ (U.map f)) e

private lemma mk_inj {C : Type*} [Category* C] {a b : C} {f g : a ⟶ b}
    (e : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  Arrow.mk_injective a b (congrArg ComposableArrows.arrowEquiv e)

private lemma action_base {T : Type*} [Category* T] (H : F.obj ⟨z.base⟩ ⥤ T)
    (hH : (weak F V).IsInvertedBy (actions H)) {a b : Grothendieck F}
    (g : (weak F V).Q.obj a ⟶ (weak F V).Q.obj b) :
    ((Construction.lift (actions H) hH).map g).base = (proj F V).map g := by
  let K := Construction.lift (actions H) hH
  have e : K ⋙ forgetAction _ _ (pushedTest H) = proj F V := by
    apply Construction.uniq
    rw [← Functor.assoc, show (weak F V).Q ⋙ K = actions H from Construction.fac _ _]
    unfold proj
    rw [Construction.fac]
    rfl
  exact mk_inj (mk_eq e g)

include hcomp hmap in
private lemma test_retract (f : x.base ⟶ z.base)
    (k : (weak F V).Q.obj (push x f) ⟶ (weak F V).Q.obj z)
    (l : (weak F V).Q.obj z ⟶ (weak F V).Q.obj (push x f))
    (hk : (proj F V).map k = 𝟙 z.base) (hl : (proj F V).map l = 𝟙 z.base)
    (hkl : (weak F V).Q.map (unit x f) ≫ k ≫ l = (weak F V).Q.map (unit x f))
    (hlk : l ≫ k = 𝟙 _) {T : Type*} [Category* T]
    (H : F.obj ⟨z.base⟩ ⥤ T) (hH : (V z.base).IsInvertedBy H) :
    Nonempty (H.obj (push x f).fiber ≅ H.obj z.fiber) := by
  let W := weak F V
  let d := W.Q.map (unit x f)
  have hA := actions_invert hcomp hmap H hH
  let K := Construction.lift (actions H) hA
  let i := 𝟙 z.base
  have hb : (K.map k).base ≫ i = i := by
    rw [action_base (z := z) H hA k, hk]
    exact Category.id_comp i
  have hc : (K.map l).base ≫ i = i := by
    rw [action_base (z := z) H hA l, hl]
    exact Category.id_comp i
  have hd : (K.map d).base ≫ i = f := by
    rw [action_base (z := z) H hA d, proj_q V (unit x f)]
    exact Category.comp_id f
  -- On the identity index the test sends `d` to an isomorphism. Cancel it in
  -- `d ≫ k ≫ l = d` to get the other inverse equation in the test category.
  have hd' : IsIso ((K.map d).act i f hd) := by
    have e : K.map d = (actions H).map (unit x f) := lift_q _ _ _
    rw [act_eq _ _ e hd (Category.comp_id f)]
    have := shift_unit x f (Category.comp_id f)
    exact H.map_isIso _
  have il : (K.map l).act i i hc ≫ (K.map k).act i i hb = 𝟙 _ := by
    have e : K.map l ≫ K.map k = 𝟙 _ := by rw [← K.map_comp, hlk, K.map_id]
    have h : (K.map l ≫ K.map k).base ≫ i = i := by rw [e]; exact Category.id_comp _
    exact (act_comp _ _ h i hc hb).symm.trans (act_eq _ _ e h (Category.id_comp i))
  have ik : (K.map k).act i i hb ≫ (K.map l).act i i hc = 𝟙 _ := by
    have e : K.map d ≫ K.map k ≫ K.map l = K.map d := by
      rw [← K.map_comp, ← K.map_comp, hkl]
    have h : (K.map d ≫ K.map k ≫ K.map l).base ≫ i = f := by rw [e]; exact hd
    have h' : (K.map k ≫ K.map l).base ≫ i = i := by
      change ((K.map k).base ≫ (K.map l).base) ≫ i = _
      rw [Category.assoc, hc, hb]
    apply (cancel_epi ((K.map d).act i f hd)).mp
    rw [Category.comp_id, ← act_comp _ _ h' _ hb hc, ← act_comp _ _ h _ hd h']
    exact act_eq _ _ e h hd
  let h : H.obj (push (push x f) i).fiber ≅ H.obj (push z i).fiber :=
    ⟨(K.map k).act i i hb, (K.map l).act i i hc, ik, il⟩
  let u (a : F.obj ⟨z.base⟩) := asIso ((F.mapId ⟨z.base⟩).hom.toNatTrans.app a)
  exact ⟨(H.mapIso (u _)).symm ≪≫ h ≪≫ H.mapIso (u _)⟩

end Comparison

/-- Suppose fibrewise weak maps are preserved by transport and by precomposition
with isomorphisms. Localize the Grothendieck construction at weak arrows over base
isomorphisms, with the projection factoring through the localization. An arrow from
`Q x` to `Q z` through which every original arrow over the same base map factors
vertically, and which cancels vertical endomorphisms of `Q z`, determines a base
arrow along which the transport of `x` and the fibre object of `z` have isomorphic
images under every functor inverting the target fibre's weak maps. -/
public theorem compare {D : Type s} [Category.{t} D] (Q : Grothendieck F ⥤ D)
    [Q.IsLocalization (weak F V)] (p : D ⥤ B) (hp : Q ⋙ p = Grothendieck.forget F)
    (hcomp : ∀ (b : B) {x y z : F.obj ⟨b⟩} (l : x ⟶ y) (f : y ⟶ z),
      IsIso l → V b f → V b (l ≫ f))
    (hmap : ∀ {b c : B} (f : b ⟶ c) {x y : F.obj ⟨b⟩} (a : x ⟶ y),
      V b a → V c ((F.map f.toLoc).toFunctor.map a))
    {x z : Grothendieck F} (e : Q.obj x ⟶ Q.obj z)
    (hfac : ∀ {y : Grothendieck F} (d : x ⟶ y),
      ComposableArrows.mk₁ (p.map e) = ComposableArrows.mk₁ (p.map (Q.map d)) →
      ∃ l : Q.obj z ⟶ Q.obj y, e ≫ l = Q.map d ∧
        ComposableArrows.mk₁ (p.map l) = ComposableArrows.mk₁ (p.map (𝟙 (Q.obj z))))
    (hcancel : ∀ v : Q.obj z ⟶ Q.obj z, p.map v = 𝟙 _ → e ≫ v = e → v = 𝟙 _) :
    ∃ f : x.base ⟶ z.base, ∀ {T : Type w} [Category.{r} T] (H : F.obj ⟨z.base⟩ ⥤ T),
      (V z.base).IsInvertedBy H →
        Nonempty (H.obj ((F.map f.toLoc).toFunctor.obj x.fiber) ≅ H.obj z.fiber) := by
  let W := weak F V
  let J := Construction.lift Q (inverts Q W)
  have : J.IsEquivalence := (inferInstance : Q.IsLocalization W).isEquivalence
  have eq : J ⋙ p = proj F V := by
    apply Construction.uniq
    rw [← Functor.assoc, show W.Q ⋙ J = Q from Construction.fac _ _]
    unfold proj
    rw [Construction.fac, hp]
  let a : W.Q.obj x ⟶ W.Q.obj z := J.preimage e
  have ha : J.map a = e := J.map_preimage (X := W.Q.obj x) (Y := W.Q.obj z) e
  obtain ⟨f, k, hk, h⟩ := rectify hcomp hmap a
  let d := unit x f
  have hd : J.map (W.Q.map d) = Q.map d := lift_q _ _ _
  have hf : ComposableArrows.mk₁ (p.map e) = ComposableArrows.mk₁ (p.map (Q.map d)) := by
    rw [← ha, ← hd]
    refine (mk_eq eq a).trans (Eq.trans ?_ (mk_eq eq (W.Q.map d)).symm)
    apply congrArg ComposableArrows.mk₁
    rw [← h, Functor.map_comp, hk]
    exact Category.comp_id _
  obtain ⟨l', hl', hlb⟩ := hfac d hf
  let l : W.Q.obj z ⟶ W.Q.obj (push x f) := J.preimage l'
  have hl : J.map l = l' := J.map_preimage (X := W.Q.obj z) (Y := W.Q.obj (push x f)) l'
  have hb : (proj F V).map l = 𝟙 z.base := by
    apply mk_inj
    refine (mk_eq eq l).symm.trans ?_
    change ComposableArrows.mk₁ (p.map (J.map l)) = _
    rw [hl, hlb, ← show J.map (𝟙 (W.Q.obj z)) = 𝟙 (Q.obj z) from J.map_id _]
    exact (mk_eq eq _).trans (congrArg ComposableArrows.mk₁ ((proj F V).map_id _))
  have al : a ≫ l = W.Q.map d := by
    apply J.map_injective
    rw [J.map_comp, ha, hl, hd, hl']
  have lk : l ≫ k = 𝟙 _ := by
    apply J.map_injective
    rw [J.map_id]
    apply hcancel
    · rw [← p.map_id (Q.obj z)]
      apply mk_inj
      refine (mk_eq eq (l ≫ k)).trans (Eq.trans ?_ (mk_eq eq (𝟙 (W.Q.obj z))).symm)
      apply congrArg ComposableArrows.mk₁
      rw [Functor.map_comp, hb, hk, (proj F V).map_id]
      exact Category.id_comp _
    · rw [← ha, ← J.map_comp, ← Category.assoc, al]
      exact congrArg J.map h
  refine ⟨f, fun H hH => test_retract hcomp hmap f k l hk hb ?_ lk H hH⟩
  rw [← Category.assoc, h]
  exact al

end MathlibExt.CategoryTheory.GrothendieckLocalizedTransport
