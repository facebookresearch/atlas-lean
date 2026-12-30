/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# K-injective resolutions compatible with a homeomorphism

The comparison is an isomorphism of cochain functors and preserves the natural
inclusion, before passage to the derived category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.SmallObject
open CochainComplex

namespace MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy

open NearbyCycleComplexes

namespace EquivariantResolution

section Iteration

-- A compatible isomorphism of continuous towers with prescribed bottom component.
private theorem towerIso {H : Type*} [Category* H] [HasZeroMorphisms H]
    {J : Type} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (A B : J ⥤ H) [A.IsWellOrderContinuous] [B.IsWellOrderContinuous]
    (b : A.obj ⊥ ≅ B.obj ⊥)
    (step : ∀ (j : J), ¬ IsMax j → ∀ e : A.obj j ≅ B.obj j,
      ∃ e' : A.obj (Order.succ j) ≅ B.obj (Order.succ j),
        A.map (homOfLE (Order.le_succ j)) ≫ e'.hom =
          e.hom ≫ B.map (homOfLE (Order.le_succ j))) :
    ∃ e : A ≅ B, e.hom.app ⊥ = b.hom := by
  classical
  let M (j : J) := A.obj j ⟶ B.obj j
  let P (j : J) (p : ∀ i, i < j → M i) (f : M j) :=
    IsIso f ∧ (∀ h : j ≤ ⊥, A.map (homOfLE h) ≫ b.hom = f ≫ B.map (homOfLE h)) ∧
      ∀ i (h : i < j), A.map (homOfLE h.le) ≫ f = p i h ≫ B.map (homOfLE h.le)
  let pick (j : J) (p : ∀ i, i < j → M i) := Classical.epsilon (P j p)
  let f := wellFounded_lt.fix (C := M) pick
  have hf (j : J) : P j (fun i _ ↦ f i) (f j) := by
    induction j using (wellFounded_lt (α := J)).induction with
    | h j ih =>
      have eq : f j = pick j (fun i _ ↦ f i) := wellFounded_lt.fix_eq (C := M) pick j
      rw [eq]
      apply Classical.epsilon_spec
      have nat (i k : J) (hik : i ≤ k) (hk : k < j) :
          A.map (homOfLE hik) ≫ f k = f i ≫ B.map (homOfLE hik) := by
        obtain h | rfl := hik.lt_or_eq
        · exact (ih k hk).2.2 i h
        · simp
      cases j using SuccOrder.limitRecOn with
      | isMin j hj =>
        obtain rfl := hj.eq_bot
        exact ⟨b.hom, inferInstance, by simp, by simp⟩
      | succ j hj _ =>
        have hl := Order.lt_succ_of_not_isMax hj
        have : IsIso (f j) := (ih j hl).1
        obtain ⟨e, he⟩ := step j hj (asIso (f j))
        refine ⟨e.hom, inferInstance, fun h ↦ (not_lt_of_ge (h.trans bot_le) hl).elim, ?_⟩
        intro i hi
        have hij := (Order.lt_succ_iff_of_not_isMax hj).mp hi
        rw [← homOfLE_comp hij hl.le, A.map_comp, B.map_comp, Category.assoc, he,
          asIso_hom, ← Category.assoc, nat i j hij hl, Category.assoc]
      | isSuccLimit j hj _ =>
        let R := (Set.principalSegIio j).monotone.functor
        let e : R ⋙ A ≅ R ⋙ B := NatIso.ofComponents
          (fun i ↦ by have : IsIso (f i.val) := (ih i.val i.property).1; exact asIso (f i.val))
          (by intro i k u; exact nat i.val k.val (leOfHom u) k.property)
        let ha := A.isColimitOfIsWellOrderContinuous j hj
        let hb := B.isColimitOfIsWellOrderContinuous j hj
        refine ⟨(ha.coconePointsIsoOfNatIso hb e).hom, inferInstance,
          fun h ↦ (hj.not_isMin (isMin_iff_eq_bot.mpr (le_bot_iff.mp h))).elim, ?_⟩
        exact fun i hi ↦ ha.comp_coconePointsIsoOfNatIso_hom hb e ⟨i, hi⟩
  have : ∀ j, IsIso (f j) := fun j ↦ (hf j).1
  refine ⟨NatIso.ofComponents (fun j ↦ asIso (f j)) ?_, ?_⟩
  · intro i j u
    obtain h | h := (leOfHom u).lt_or_eq
    · exact (hf j).2.2 _ h
    · subst i
      rw [Subsingleton.elim u (𝟙 j)]
      simp
  · simpa using (hf ⊥).2.1 le_rfl |>.symm

variable {D : Type 1} [Category.{0} D] [HasColimits D] [HasZeroMorphisms D]

private theorem iterationComparison (F : D ⥤ D) [F.IsEquivalence]
    (T : D ⥤ D) (η : 𝟭 D ⟶ T) (e : F ⋙ T ≅ T ⋙ F)
    (he : ∀ X, η.app (F.obj X) ≫ e.hom.app X = F.map (η.app X))
    (J : Type) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] :
    ∃ i : F ⋙ (SuccStruct.ofNatTrans η).iteration J ≅
        (SuccStruct.ofNatTrans η).iteration J ⋙ F,
      ∀ X, ((SuccStruct.ofNatTrans η).ιIteration J).app (F.obj X) ≫ i.hom.app X =
        F.map (((SuccStruct.ofNatTrans η).ιIteration J).app X) := by
  let S := SuccStruct.ofNatTrans η
  let W := S.iterationFunctor J
  let L := (whiskeringLeft D D D).obj F
  let R := (whiskeringRight D D D).obj F
  have : (W ⋙ L).IsWellOrderContinuous :=
    ⟨fun j hj ↦ ⟨isColimitOfPreserves L (W.isColimitOfIsWellOrderContinuous j hj)⟩⟩
  have : (W ⋙ R).IsWellOrderContinuous :=
    ⟨fun j hj ↦ ⟨isColimitOfPreserves R (W.isColimitOfIsWellOrderContinuous j hj)⟩⟩
  let a : W.obj ⊥ ≅ 𝟭 D := S.iterationFunctorObjBotIso J
  let b : (W ⋙ L).obj ⊥ ≅ (W ⋙ R).obj ⊥ := L.mapIso a ≪≫ (R.mapIso a).symm
  have step (j : J) (hj : ¬ IsMax j) (i : (W ⋙ L).obj j ≅ (W ⋙ R).obj j) :
      ∃ i' : (W ⋙ L).obj (Order.succ j) ≅ (W ⋙ R).obj (Order.succ j),
        L.map (W.map (homOfLE (Order.le_succ j))) ≫ i'.hom =
          i.hom ≫ R.map (W.map (homOfLE (Order.le_succ j))) := by
    let t : W.obj (Order.succ j) ≅ W.obj j ⋙ T := S.iterationFunctorObjSuccIso j hj
    refine ⟨L.mapIso t ≪≫ isoWhiskerRight i T ≪≫ isoWhiskerLeft (W.obj j) e ≪≫
      (R.mapIso t).symm, ?_⟩
    have ht : W.map (homOfLE (Order.le_succ j)) = whiskerLeft (W.obj j) η ≫ t.inv :=
      S.iterationFunctor_map_succ j hj
    rw [ht, L.map_comp, R.map_comp]
    simp only [Iso.trans_hom, mapIso_hom, Iso.symm_hom, mapIso_inv, Category.assoc,
      ← L.map_comp_assoc, Iso.inv_hom_id, L.map_id, Category.id_comp]
    apply NatTrans.ext
    funext X
    change η.app ((W.obj j).obj (F.obj X)) ≫ T.map (i.hom.app X) ≫
      e.hom.app ((W.obj j).obj X) ≫ _ = i.hom.app X ≫ F.map (η.app ((W.obj j).obj X)) ≫ _
    rw [← Category.assoc, ← η.naturality, Functor.id_map, Category.assoc, ← Category.assoc
      (η.app _), ← he]
    rfl
  obtain ⟨u, hu⟩ := towerIso (W ⋙ L) (W ⋙ R) b step
  let c := S.isColimitIterationCocone J
  let hL := isColimitOfPreserves L c
  let hR := isColimitOfPreserves R c
  refine ⟨hL.coconePointsIsoOfNatIso hR u, ?_⟩
  have h : L.map (S.ιIteration J) ≫ (hL.coconePointsIsoOfNatIso hR u).hom =
      R.map (S.ιIteration J) := by
    change L.map (a.inv ≫ (S.iterationCocone J).ι.app ⊥) ≫ _ =
      R.map (a.inv ≫ (S.iterationCocone J).ι.app ⊥)
    rw [L.map_comp, R.map_comp, Category.assoc]
    have hbot := hL.comp_coconePointsIsoOfNatIso_hom hR u ⊥
    rw [hu] at hbot
    rw [show L.map ((S.iterationCocone J).ι.app ⊥) ≫ _ = b.hom ≫
      R.map ((S.iterationCocone J).ι.app ⊥) from hbot]
    simp [b, ← L.map_comp_assoc]
  exact fun X ↦ congrArg (fun f ↦ f.app X) h

end Iteration

-- The two equivalences agree up to isomorphism on the coproduct of an entire orbit.
private theorem orbit {A B : Type*} [Category* A] [Category* B]
    [HasCoproductsOfShape ℤ A] [HasCoproductsOfShape ℤ B]
    (L R : A ⥤ B) [L.IsEquivalence] [R.IsEquivalence]
    (P : A → Prop) (h : ∀ X Y, (L.obj X ≅ R.obj Y) → (P X ↔ P Y))
    (X : A) (hx : P X) : ∃ o : ℤ → A, o 0 = X ∧ (∀ n, P (o n)) ∧
      Nonempty (L.obj (∐ o) ≅ R.obj (∐ o)) := by
  let p : Subtype P → Subtype P := fun Y ↦ ⟨R.objPreimage (L.obj Y.val),
    (h _ _ (R.objObjPreimageIso _).symm).mp Y.property⟩
  let m : Subtype P → Subtype P := fun Y ↦ ⟨L.objPreimage (R.obj Y.val),
    (h _ _ (L.objObjPreimageIso _)).mpr Y.property⟩
  let x : Subtype P := ⟨X, hx⟩
  let a : ℤ → Subtype P
    | .ofNat n => p^[n] x
    | .negSucc n => m^[n + 1] x
  let o : ℤ → A := fun n ↦ (a n).val
  have e (n : ℤ) : Nonempty (L.obj (o n) ≅ R.obj (o (n + 1))) := by
    match n with
    | .ofNat n =>
      change Nonempty (L.obj (p^[n] x).val ≅ R.obj (p^[n + 1] x).val)
      rw [Function.iterate_succ_apply']
      exact ⟨(R.objObjPreimageIso _).symm⟩
    | .negSucc 0 => exact ⟨L.objObjPreimageIso (R.obj X)⟩
    | .negSucc (n + 1) =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      change Nonempty (L.obj (m^[n + 2] x).val ≅ R.obj (m^[n + 1] x).val)
      rw [Function.iterate_succ_apply' m (n + 1)]
      exact ⟨L.objObjPreimageIso _⟩
  let u := Equiv.addRight (1 : ℤ)
  let v : ∐ (fun n ↦ L.obj (o n)) ≅ ∐ ((fun n ↦ R.obj (o n)) ∘ u) :=
    Sigma.mapIso (fun n ↦ (e n).some)
  exact ⟨o, rfl, fun n ↦ (a n).property, ⟨PreservesCoproduct.iso L o ≪≫ v ≪≫
    Sigma.reindex u _ ≪≫ (PreservesCoproduct.iso R o).symm⟩⟩

private theorem underPushout {A : Type*} [Category* A] [HasColimitsOfSize.{0, 0} A]
    {X : A} (o : ℤ → Under X) :
    IsPushout (Limits.Sigma.map (fun n ↦ (o n).hom))
      (Sigma.desc (fun _ : ℤ ↦ 𝟙 X))
      (Sigma.desc (fun n ↦ (Sigma.ι o n).right)) (∐ o).hom := by
  let f := Limits.Sigma.map (fun n ↦ (o n).hom)
  let g := Sigma.desc (fun _ : ℤ ↦ 𝟙 X)
  let r := Sigma.desc (fun n ↦ (Sigma.ι o n).right)
  have w : f ≫ r = g ≫ (∐ o).hom := by
    apply Sigma.hom_ext
    intro n
    simp only [f, r, g, Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Under.w,
      Category.id_comp]
  let leg (s : PushoutCocone f g) (n : ℤ) : o n ⟶ Under.mk s.inr :=
    Under.homMk (Sigma.ι (fun n ↦ (o n).right) n ≫ s.inl) (by
      have h := congrArg (Sigma.ι (fun _ ↦ X) n ≫ ·) s.condition
      simpa only [f, g, Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, Category.id_comp] using! h)
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s ↦ (Sigma.desc (leg s)).right)
    ?_ (fun s ↦ Under.w (Sigma.desc (leg s))) ?_⟩⟩
  · intro s
    apply Sigma.hom_ext
    intro n
    rw [Sigma.ι_comp_desc_assoc]
    exact congrArg (fun z ↦ z.right) (Sigma.ι_comp_desc (leg s) n)
  · intro s k h₁ h₂
    let t : ∐ o ⟶ Under.mk s.inr := Under.homMk k h₂
    suffices t = Sigma.desc (leg s) from congrArg (fun z ↦ z.right) this
    apply Sigma.hom_ext
    intro n
    rw [Sigma.ι_comp_desc]
    apply Under.UnderMorphism.ext
    have h := congrArg (Sigma.ι (fun n ↦ (o n).right) n ≫ ·) h₁
    simpa only [r, Sigma.ι_comp_desc_assoc] using! h

variable {C : Type 1} [Category.{0} C] [Abelian C] [IsGrothendieckAbelian.{0} C]

local notation "D" => CochainComplex C ℤ

private def MonoQuasiIso {X Y : D} (f : X ⟶ Y) : Prop := Mono f ∧ QuasiIso f

omit [IsGrothendieckAbelian.{0} C] in
private theorem monoQuasiIsoIso {U V X Y : D} {f : U ⟶ V} {g : X ⟶ Y}
    (i : Arrow.mk f ≅ Arrow.mk g) : MonoQuasiIso f ↔ MonoQuasiIso g :=
  and_congr ((MorphismProperty.monomorphisms D).arrow_mk_iso_iff i)
    (quasiIso_iff_of_arrow_mk_iso f g i)

omit [IsGrothendieckAbelian.{0} C] in
private theorem monoQuasiIsoPushout {U V X Y : D} {f : U ⟶ V} {g : X ⟶ Y}
    {a : U ⟶ X} {b : V ⟶ Y} (sq : IsPushout f a b g) (hf : MonoQuasiIso f) : MonoQuasiIso g := by
  have : Mono f := hf.1
  have : Mono g := Abelian.mono_inr_of_isColimit _ _ sq.isColimit
  refine ⟨this, (HomologicalComplex.quasiIso_iff_acyclic_cokernel g).2 ?_⟩
  have := isIso_cokernel_map_of_isPushout sq
  have hc := (HomologicalComplex.quasiIso_iff_acyclic_cokernel f).1 hf.2
  exact fun n ↦ (hc n).of_iso (asIso (cokernel.map _ _ _ _ sq.w))

private theorem monoQuasiIsoSum {U V : ℤ → (D ⥤ D)} (f : ∀ n, U n ⟶ V n)
    (hf : ∀ n X, MonoQuasiIso ((f n).app X)) (X : D) :
    MonoQuasiIso ((Limits.Sigma.map f).app X) := by
  let E := (evaluation D D).obj X
  let a (n : ℤ) := E.map (f n)
  have e : Arrow.mk (Limits.Sigma.map a) ≅ Arrow.mk (E.map (Limits.Sigma.map f)) :=
    Arrow.isoMk (asIso (sigmaComparison E U)) (asIso (sigmaComparison E V)) (by
      apply Sigma.hom_ext
      intro n
      simp only [Arrow.mk_hom, asIso_hom, ι_comp_sigmaComparison_assoc, Sigma.ι_map_assoc,
        ι_comp_sigmaComparison, ← E.map_comp, Sigma.ι_map, a])
  apply (monoQuasiIsoIso e).mp
  have : ∀ n, Mono (a n) := fun n ↦ (hf n X).1
  exact ⟨by infer_instance, quasiIso_sigmaMap C _ _ a (fun n ↦ (hf n X).2)⟩

omit [IsGrothendieckAbelian.{0} C] in
private theorem monoQuasiIsoConjugate (F : D ⥤ D) [F.IsEquivalence]
    (hF : ∀ {X Y} (f : X ⟶ Y), QuasiIso (F.map f) ↔ QuasiIso f)
    (P Q : Under (𝟭 D))
    (e : (Under.post ((whiskeringLeft D D D).obj F)).obj P ≅
      (Under.post ((whiskeringRight D D D).obj F)).obj Q) :
    (∀ X, MonoQuasiIso (P.hom.app X)) ↔ ∀ X, MonoQuasiIso (Q.hom.app X) := by
  have h (X : D) : MonoQuasiIso (P.hom.app (F.obj X)) ↔ MonoQuasiIso (Q.hom.app X) := by
    let i : F ⋙ P.right ≅ Q.right ⋙ F := (Under.forget F).mapIso e
    have hi : P.hom.app (F.obj X) ≫ i.hom.app X = F.map (Q.hom.app X) :=
      congrArg (fun f ↦ f.app X) (Under.w e.hom)
    have a : Arrow.mk (P.hom.app (F.obj X)) ≅ Arrow.mk (F.map (Q.hom.app X)) :=
      Arrow.isoMk (Iso.refl _) (i.app X) (by simpa using! hi.symm)
    exact (monoQuasiIsoIso a).trans (and_congr
      ⟨F.mono_of_mono_map, fun _ ↦ F.map_mono _⟩ (hF _))
  refine ⟨fun hp X ↦ (h X).mp (hp _), fun hq X ↦ ?_⟩
  let u := F.objObjPreimageIso X
  exact (monoQuasiIsoIso (f := P.hom.app (F.obj (F.objPreimage X))) (g := P.hom.app X)
    (Arrow.isoMk u (P.right.mapIso u) (P.hom.naturality u.hom))).mp ((h _).mpr (hq _))

-- Pointed endofunctors form the category under the identity functor.
private theorem symmetricStep (F : D ⥤ D) [F.IsEquivalence]
    (hF : ∀ {X Y} (f : X ⟶ Y), QuasiIso (F.map f) ↔ QuasiIso f) :
    ∃ (T : D ⥤ D) (η : 𝟭 D ⟶ T) (e : F ⋙ T ≅ T ⋙ F),
      (∀ X, η.app (F.obj X) ≫ e.hom.app X = F.map (η.app X)) ∧
      (∀ X, MonoQuasiIso (η.app X)) ∧
      ∀ X, ∃ k : (kInjectiveResolutionFunctor C).obj X ⟶ T.obj X,
        (kInjectiveResolutionInclusion C).app X ≫ k = η.app X := by
  let L : Under (𝟭 D) ⥤ Under F := Under.post ((whiskeringLeft D D D).obj F)
  let R : Under (𝟭 D) ⥤ Under F := Under.post ((whiskeringRight D D D).obj F)
  have : L.IsEquivalence :=
    (Under.postEquiv (𝟭 D) ((whiskeringLeft D D D).obj F).asEquivalence).isEquivalence_functor
  have : R.IsEquivalence :=
    (Under.postEquiv (𝟭 D) ((whiskeringRight D D D).obj F).asEquivalence).isEquivalence_functor
  let P : Under (𝟭 D) := Under.mk (kInjectiveResolutionInclusion C)
  have hp (X : D) : MonoQuasiIso (P.hom.app X) := by
    change MonoQuasiIso ((kInjectiveResolutionInclusion C).app X)
    exact ⟨HomologicalComplex.mono_of_mono_f _ (fun n ↦ by infer_instance), inferInstance⟩
  obtain ⟨o, ho, hg, ⟨u⟩⟩ := orbit L R (fun Y ↦ ∀ X, MonoQuasiIso (Y.hom.app X))
    (monoQuasiIsoConjugate F hF) P hp
  refine ⟨(∐ o).right, (∐ o).hom, (Under.forget F).mapIso u, ?_, ?_, ?_⟩
  · exact fun X ↦ congrArg (fun f ↦ f.app X) (Under.w u.hom)
  · intro X
    exact monoQuasiIsoPushout ((underPushout o).map ((evaluation D D).obj X))
      (monoQuasiIsoSum (fun n ↦ (o n).hom) hg X)
  · let t : P ⟶ ∐ o := eqToHom ho.symm ≫ Sigma.ι o 0
    exact fun X ↦ ⟨t.right.app X, congrArg (fun f ↦ f.app X) (Under.w t)⟩

-- Each structure map into a tower with no last stage factors through a resolution.
private theorem stageFactors (T : D ⥤ D) (η : 𝟭 D ⟶ T)
    (hf : ∀ X, ∃ k : (kInjectiveResolutionFunctor C).obj X ⟶ T.obj X,
      (kInjectiveResolutionInclusion C).app X ≫ k = η.app X)
    {J : Type} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J]
    (X : D) (j : J) :
    let S := SuccStruct.ofNatTrans η
    let Z := ((S.iterationFunctor J).obj j).obj X
    ∃ k : (kInjectiveResolutionFunctor C).obj Z ⟶ (S.iteration J).obj X,
      (kInjectiveResolutionInclusion C).app Z ≫ k = ((S.iterationCocone J).ι.app j).app X := by
  intro S Z
  obtain ⟨k, hk⟩ := hf Z
  have hj : ¬ IsMax j := not_isMax_of_lt (exists_gt j).choose_spec
  let L := S.iterationCocone J
  refine ⟨k ≫ (S.iterationFunctorObjSuccIso j hj).inv.app X ≫ (L.ι.app (Order.succ j)).app X, ?_⟩
  have h := L.w (homOfLE (Order.le_succ j))
  rw [S.iterationFunctor_map_succ j hj] at h
  rw [← Category.assoc, hk]
  simpa only [NatTrans.comp_app, Category.assoc] using! congrArg (fun f ↦ f.app X) h

private theorem termInjective (T : D ⥤ D) (η : 𝟭 D ⟶ T)
    (hg : ∀ X, MonoQuasiIso (η.app X))
    (hf : ∀ X, ∃ k : (kInjectiveResolutionFunctor C).obj X ⟶ T.obj X,
      (kInjectiveResolutionInclusion C).app X ≫ k = η.app X)
    (κ : Cardinal.{0}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [NoMaxOrder κ.ord.ToType] [IsCardinalFiltered κ.ord.ToType κ]
    (hs : HasCardinalLT (Subobject (separator C)) κ) (K : D) (n : ℤ) :
    Injective ((((SuccStruct.ofNatTrans η).iteration κ.ord.ToType).obj K).X n) := by
  let S := SuccStruct.ofNatTrans η
  let W := S.iterationFunctor κ.ord.ToType
  let ev := HomologicalComplex.eval C (.up ℤ) n
  let E := (evaluation D D).obj K ⋙ ev
  have hc := isColimitOfPreserves E (S.isColimitIterationCocone κ.ord.ToType)
  have : ∀ i j (u : i ⟶ j), Mono ((W ⋙ E).map u) := by
    intro i j u
    have : Mono ((W.map u).app K) :=
      SuccStruct.mono_ofNatTrans_iterationFunctor_map_app T η (fun Y ↦ (hg Y).1) κ i j u K
    exact ev.map_mono ((W.map u).app K)
  rw [injective_iff_rlp_monomorphisms_zero,
    ← IsGrothendieckAbelian.generatingMonomorphisms_rlp (isSeparator_separator C)]
  intro U V i hi
  rcases hi with ⟨A⟩
  constructor
  intro f g sq
  have hA := hs.of_injective _ (Subobject.map_obj_injective A.arrow)
  obtain ⟨j, a, ha⟩ := IsGrothendieckAbelian.IsPresentable.surjectivity hc hA f
  obtain ⟨k, hk⟩ := stageFactors T η hf K j
  let Z := (W.obj j).obj K
  let b := a ≫ ((kInjectiveResolutionInclusion C).app Z).f n
  refine CommSq.HasLift.mk' ⟨Injective.factorThru b A.arrow ≫ k.f n, ?_,
    (isZero_zero C).eq_of_tgt _ _⟩
  rw [← Category.assoc, Injective.comp_factorThru, ha]
  dsimp only [b]
  rw [Category.assoc, ← HomologicalComplex.comp_f, hk]
  rfl

private theorem smallSubobjects {A : Type 1} [Small.{0} A] {κ : Cardinal.{0}}
    (h : Cardinal.mk (Shrink.{0} A) < κ) : HasCardinalLT A κ :=
  (hasCardinalLT_iff_of_equiv (equivShrink.{0} A) κ).2
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 h)

open MorphismProperty in
private theorem iterateResolves (T : D ⥤ D) (η : 𝟭 D ⟶ T)
    (hg : ∀ X, MonoQuasiIso (η.app X))
    (hf : ∀ X, ∃ k : (kInjectiveResolutionFunctor C).obj X ⟶ T.obj X,
      (kInjectiveResolutionInclusion C).app X ≫ k = η.app X) :
    ∃ (κ : Cardinal.{0}) (_ : OrderBot κ.ord.ToType),
      (∀ X, QuasiIso (((SuccStruct.ofNatTrans η).ιIteration κ.ord.ToType).app X)) ∧
      ∀ X, (((SuccStruct.ofNatTrans η).iteration κ.ord.ToType).obj X).IsKInjective := by
  let μ := Cardinal.mk (Shrink.{0} (Subobject (separator C)))
  let ν := Cardinal.prod (fun _ : ℤ ↦ acyclicComplexSizeBound C)
  obtain ⟨κ, hκ, hb⟩ : ∃ κ : Cardinal.{0}, κ.IsRegular ∧ HasCardinalLT (max μ ν).out κ :=
    HasCardinalLT.exists_regular_cardinal _
  have hb' : max μ ν < κ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] using hb
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ.ne_zero
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro X
    let Q := HomologicalComplex.quasiIso C (.up ℤ)
    have : Q.IsStableUnderTransfiniteCompositionOfShape κ.ord.ToType := by
      apply IsStableUnderTransfiniteCompositionOfShape.of_isStableUnderColimitsOfShape
      intro J _ _ _ _
      dsimp only [Q]
      infer_instance
    have h := ((SuccStruct.ofNatTrans η).transfiniteCompositionOfShapeιIteration
      κ.ord.ToType).ofLE (SuccStruct.ofNatTrans_prop_le_inverseImage η Q X (fun Z ↦ (hg Z).2))
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ h.map.mem
  · intro X
    apply isKInjective_of_small_boundedAbove_acyclic _
      (termInjective T η hg hf κ (smallSubobjects ((le_max_left μ ν).trans_lt hb')) X)
    intro M hM _ hsize f
    have hcard : HasCardinalLT (Subobject M) κ := smallSubobjects
      ((complexSubobject_cardinality_le C M _ hsize).trans_lt ((le_max_right μ ν).trans_lt hb'))
    obtain ⟨j, g, rfl⟩ := SuccStruct.exists_factor_ofNatTrans_iterationCocone T η
      (fun Z ↦ (hg Z).1) κ M X hcard f
    obtain ⟨k, hk⟩ := stageFactors T η hf X j
    rw [← hk]
    obtain ⟨h⟩ := IsKInjective.nonempty_homotopy_zero
      (g ≫ (kInjectiveResolutionInclusion C).app _) hM
    exact ⟨by simpa only [Category.assoc, zero_comp] using! h.compRight k⟩

end EquivariantResolution

open EquivariantResolution

/-- For a self-homeomorphism $d$ of a space $V$, a functorial K-injective resolution
$K \to R(K)$ of unbounded cochain complexes of sheaves of rational vector spaces on $V$,
with a natural isomorphism $R(d_*K) \cong d_*R(K)$ identifying the resolution map of
$d_*K$ with the direct image of the resolution map of $K$. -/
public def homeomorphismResolution {V : TopCat.{0}} (d : V ≅ V) :
    Σ R : FunctorialResolution V, DeckResolutionComparison R d := by
  let F := cochainPushforward d.hom
  let E := sheafPushforwardEquivalence d
  have : F.IsEquivalence := (E.mapHomologicalComplex (.up ℤ)).isEquivalence_functor
  have : E.functor.Additive := preservesFiniteColimits_le_additiveFunctor _ _ E.functor
    (by infer_instance)
  have hF : ∀ {X Y : QCochain V} (f : X ⟶ Y), QuasiIso (F.map f) ↔ QuasiIso f :=
    fun f ↦ HomologicalComplex.quasiIso_map_iff_of_preservesHomology f E.functor
  apply Classical.choice
  obtain ⟨T, η, e, he, hg, hf⟩ := symmetricStep F hF
  obtain ⟨κ, hκ, hq, hi⟩ := iterateResolves T η hg hf
  obtain ⟨i, h⟩ := iterationComparison F T η e he κ.ord.ToType
  exact ⟨⟨⟨_, _, hq, hi⟩, i, h⟩⟩

end MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy

namespace WantedExt.AlgebraicGeometry.NearbyCycles

open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.ComplexAnalytification
open _root_.MathlibExt.AlgebraicGeometry.PerverseSheaves
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleGeometry
open _root_.MathlibExt.AlgebraicGeometry.NearbyCycleMonodromy

-- The variety hypothesis belongs to the nearby-cycles statement; the resolution itself
-- works for a self-homeomorphism of any space.
/-- A functorial K-injective resolution on the exponential cover that is compatible with the deck
transformation. For a complex variety $X$ and a regular function $s$ on $X$, let
$\widetilde{X} = \{(x, z) \in X(\mathbb{C}) \times \mathbb{C} : s(x) = e^{2\pi i z}\}$ be the
exponential cover and $d(x, z) = (x, z + 1)$ its deck transformation. This constructs a functorial
resolution $K \to R(K)$ of cochain complexes of sheaves of $\mathbb{Q}$-vector spaces on
$\widetilde{X}$ by K-injective complexes (a natural quasi-isomorphism), together with a natural
isomorphism $R(d_*K) \cong d_*R(K)$ that carries the inclusion $d_*K \to R(d_*K)$ to $d_*$ of the
inclusion $K \to R(K)$. -/
public def deckCompatibleResolver
    (X : ComplexScheme) [IsComplexVariety X] (s : Γ(X.left, ⊤)) :
    DeckCompatibleCycleResolution X s :=
  let R := homeomorphismResolution (deckIso X s 1)
  ⟨R.1, R.2⟩

end WantedExt.AlgebraicGeometry.NearbyCycles
