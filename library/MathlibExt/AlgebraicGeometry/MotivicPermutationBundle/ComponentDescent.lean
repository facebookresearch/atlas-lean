/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.Evaluation

/-!
# Coordinate descent over scheme-valued points

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and an action
`r : H →* Equiv.Perm (Fin n)`, a scheme-valued group element permutes invariant coordinates by
`r(h)⁻¹` on the component selected by the idempotent of `h` in the product ring `H → k`.
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open _root_.CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- The global function on `Spec (H → k)` given by the indicator of `h`. -/
public abbrev idem (h : H) := (Scheme.ΓSpecIso (.of (constantRing k H))).inv
    (componentIdempotent (k := k) h)

omit [Fintype H] in
private lemma eval_idem (h l : H) (U : P.base.scheme.left.Opens) [DecidableEq H] :
    componentMap P l U ((fstP P).left.appLE ⊤ (W P U) le_top (idem (k := k) h)) =
      if l = h then 1 else 0 := by
  refine (ConcreteCategory.congr_hom (component_group P l U) (idem (k := k) h)).trans ?_
  have eqn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Pi.evalRingHom (fun _ : H ↦ k) l))) (componentIdempotent (k := k) h)
  change _ = (constantPoint (k := k) l).left.appTop (idem (k := k) h) at eqn
  change chartScalars P U ((constantPoint (k := k) l).left.appTop (idem (k := k) h)) = _
  rw [← eqn]
  change chartScalars P U ((Scheme.ΓSpecIso (.of k)).inv (componentIdempotent (k := k) h l)) = _
  by_cases e : l = h <;> simp [componentIdempotent, e]

private lemma universal_descent (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U)
    (m : sections P r U) (j : Fin n) :
    (act P).left.appLE (V P U) (W P U) (stable P U).ge (coords P r U m j) =
      ∑ h : H, (fstP P).left.appLE ⊤ (W P U) le_top (idem (k := k) h) *
        (sndP P).left.app (V P U) (coords P r U m ((r h).symm j)) := by
  classical
  have fin := (etale_finite P).2
  have hi := sectionComponents_iso P U (hU.preimage P.projection.left)
  apply (ConcreteCategory.bijective_of_isIso (chartComponents P U)).injective
  funext l
  change translatedTuple P U _ l = (componentMap P l U).hom (∑ _, _)
  rw [trApp_apply, map_sum]
  have eqn : trApp P U l (coords P r U m j) = coords P r U m ((r l).symm j) :=
    ((action_coeff_apply P l U _).symm.trans (congrArg (fun f : invariantModule P r ⟶ coeff P ↦
      f.app U m)
      (translate_coordinate P r l j)))
  rw [eqn]
  have term (h : H) : (componentMap P l U).hom ((fstP P).left.appLE ⊤ (W P U) le_top (idem
    (k := k) h) *
      (sndP P).left.app (V P U) (coords P r U m ((r h).symm j))) =
      (if l = h then 1 else 0) * coords P r U m ((r h).symm j) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (eval_idem P h l U) (ConcreteCategory.congr_hom
      (component_base P l U) _)
  refine ((Finset.sum_congr rfl (fun h _ ↦ term h)).trans ?_).symm
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- An invariant tuple pulled back along a test-point action is the component-weighted
permutation of the original tuple. -/
public lemma test_descent {T : Over (Spec (.of k))} (g : T ⟶ constantScheme (H := H))
    (u : T ⟶ P.total.scheme)
    (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) (m : sections P r U) (j : Fin n)
    (O : T.left.Opens) (ho : O ≤ u.left ⁻¹ᵁ V P U) (ha : O ≤ (P.actPoint T g u).left ⁻¹ᵁ V P U) :
    (P.actPoint T g u).left.appLE (V P U) O ha (coords P r U m j) =
      ∑ h : H, g.left.appLE ⊤ O le_top (idem (k := k) h) * u.left.appLE (V P U) O ho
        (coords P r U m ((r h).symm j)) := by
  let w := lift g u
  have ws : w.left ≫ (sndP P).left = u.left := congrArg Over.Hom.left (lift_snd g u)
  have wf : w.left ≫ (fstP P).left = g.left := congrArg Over.Hom.left (lift_fst g u)
  have wa : w.left ≫ (act P).left = (P.actPoint T g u).left := by
    change (w ≫ act P).left = _
    apply congrArg (fun a : T ⟶ P.total.scheme ↦ a.left)
    simp only [w, act, FreeQuotient.actPoint, ← Category.assoc, lift_whiskerLeft]
  have hw : O ≤ w.left ⁻¹ᵁ W P U := by change O ≤ (w.left ≫ (sndP P).left) ⁻¹ᵁ V P U; rwa [ws]
  let t := w.left.appLE (W P U) O hw
  have ea : (act P).left.appLE (V P U) (W P U) (stable P U).ge ≫ t = (P.actPoint T g u).left.appLE
    (V P U) O ha :=
    (Scheme.Hom.appLE_comp_appLE ..).trans (appLE_ext wa)
  have ef : (fstP P).left.appLE ⊤ (W P U) le_top ≫ t = g.left.appLE ⊤ O le_top :=
    (Scheme.Hom.appLE_comp_appLE ..).trans (appLE_ext wf)
  have es : (sndP P).left.app (V P U) ≫ t = u.left.appLE (V P U) O ho := by
    rw [Scheme.Hom.app_eq_appLE]; exact (Scheme.Hom.appLE_comp_appLE ..).trans (appLE_ext ws)
  have e := congrArg (fun x ↦ t.hom x) (universal_descent P r U hU m j)
  rw [map_sum] at e
  refine (ConcreteCategory.congr_hom ea _).symm.trans (e.trans ?_)
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  exact (map_mul t.hom _ _).trans (congrArg₂ (· * ·) (ConcreteCategory.congr_hom ef _)
    (ConcreteCategory.congr_hom es _))

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
open _root_.AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction)
namespace MotivicPermutationDescent

private lemma conjugate_homEquiv {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D} {G G' : D
    ⥤ C}
    (A : F ⊣ G) (B : F' ⊣ G') (t : F' ⟶ F) {M : C} {N : D} (s : F.obj M ⟶ N) :
    B.homEquiv _ _ (t.app M ≫ s) = A.homEquiv _ _ s ≫ (conjugateEquiv A B t).app N := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv,
    Category.assoc, ← NatTrans.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit]

/-- Pull an adjoint coordinate along a second scheme map, using the unit comparison. -/
public abbrev pullCoord {X Y T : Scheme.{0}} (p : X ⟶ Y) (v : T ⟶ X) {M : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward p).obj (structureModule X)) :
    (Scheme.Modules.pullback (v ≫ p)).obj M ⟶ structureModule T :=
  (Scheme.Modules.pullbackComp v p).inv.app M ≫
    (Scheme.Modules.pullback v).map (((pullbackPushforwardAdjunction p).homEquiv M _).symm a) ≫
    (pullbackUnit T X v).hom

private lemma adj_pullCoord {X Y T : Scheme.{0}} (p : X ⟶ Y) (v : T ⟶ X) {M : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward p).obj (structureModule X)) :
    (pullbackPushforwardAdjunction (v ≫ p)).homEquiv _ _ (pullCoord p v a) =
      a ≫ (Scheme.Modules.pushforward p).map
      (SheafOfModules.unitToPushforwardObjUnit v.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp v p).hom.app _ := by
  let s := ((pullbackPushforwardAdjunction p).homEquiv M _).symm a
  have unitv : (pullbackPushforwardAdjunction v).homEquiv _ _ (pullbackUnit T X v).hom =
      SheafOfModules.unitToPushforwardObjUnit v.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  have c := conjugate_homEquiv
    ((pullbackPushforwardAdjunction p).comp (pullbackPushforwardAdjunction v))
    (pullbackPushforwardAdjunction (v ≫ p))
    (Scheme.Modules.pullbackComp v p).inv (M := M) ((Scheme.Modules.pullback v).map s ≫
      (pullbackUnit T X v).hom)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_homEquiv, Equiv.trans_apply]
    at c
  refine c.trans ?_
  let z : structureModule X ⟶ (Scheme.Modules.pushforward v).obj (structureModule T) :=
    SheafOfModules.unitToPushforwardObjUnit v.toRingCatSheafHom
  rw [(pullbackPushforwardAdjunction v).homEquiv_naturality_left s (pullbackUnit T X v).hom, unitv]
  refine (((pullbackPushforwardAdjunction p).homEquiv_naturality_right s z) =≫ _).trans ?_
  exact ((congrArg (· ≫ (Scheme.Modules.pushforward p).map z)
    ((pullbackPushforwardAdjunction p).homEquiv M _ |>.apply_symm_apply a)) =≫ _).trans
    (Category.assoc _ _ _)

/-- On sections, the adjoint of a transported coordinate is pullback of functions. -/
public lemma adj_transport_apply {X Y T : Scheme.{0}} (p : X ⟶ Y) (v : T ⟶ X) {M : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward p).obj (structureModule X)) (q : T ⟶ Y) (e : q = v ≫ p)
    (U : Y.Opens) (m : Γ(M, U)) :
    ((pullbackPushforwardAdjunction q).homEquiv _ _
      ((Scheme.Modules.pullbackCongr e).hom.app M ≫ pullCoord p v a)).app U m =
      v.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ U) (e ▸ le_rfl) (a.app U m) := by
  subst q
  change ((pullbackPushforwardAdjunction _).homEquiv _ _ (𝟙 _ ≫ pullCoord p v a)).app U m = _
  rw [Category.id_comp, adj_pullCoord]
  exact (congrArg (fun f ↦ (f : Γ(X, p ⁻¹ᵁ U) ⟶ Γ(T, (v ≫ p) ⁻¹ᵁ U)) (a.app U m))
    (v.appLE_eq_app (U := p ⁻¹ᵁ U))).symm

end MotivicPermutationDescent
