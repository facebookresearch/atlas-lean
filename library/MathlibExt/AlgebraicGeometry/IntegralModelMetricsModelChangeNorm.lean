/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModelLineMetrics
public import MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Invariance of the integral model norm under domination

Let `X` be a scheme over a complete non-archimedean normed field `K`, and let `L` be an
`𝒪_X`-module. Consider two integral models of `(X, L)` that are proper, flat, finitely presented,
and projective over the valuation ring of `K`. If a map of models induces the identity on `X` and
identifies the model line bundles compatibly with `L`, then any choices of integral frames give
the same fibre norm at every non-archimedean point of `X`.

## References

* [X. Yuan and S.-W. Zhang, *Adelic Line Bundles on Quasi-projective Varieties*
  (arXiv:2105.13587v9, §A.5.1, pp. 238–239)][yuanZhang2025adelic]
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.IntegralModelMetrics

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite IsLocalRing
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.ModelLineMetrics
open scoped TensorProduct

private abbrev St {S : Scheme.{0}} (N : S.Modules) (y : S) :=
  ↑(TopCat.Presheaf.stalk N.val.presheaf y : AddCommGrpCat.{0})

private def germMap {S T : Scheme.{0}} {A : T.Modules} {B : S.Modules} (g : S ⟶ T)
    (φ : A ⟶ (Scheme.Modules.pushforward g).obj B) (y : S) (m : St A (g y)) : St B y :=
  B.presheaf.stalkPushforward _ g.base y
    ((TopCat.Presheaf.stalkFunctor _ (g y)).map φ.mapPresheaf m)

private theorem germMap_germ {S T : Scheme.{0}} {A : T.Modules} {B : S.Modules} (g : S ⟶ T)
    (φ : A ⟶ (Scheme.Modules.pushforward g).obj B) (y : S) {U : T.Opens} (hy : g y ∈ U)
    (s : Γ(A, U)) :
    germMap g φ y (A.presheaf.germ U (g y) hy s) =
      B.presheaf.germ (g ⁻¹ᵁ U) y hy (φ.app U s) := by
  unfold germMap
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.stalkPushforward_germ_apply _ _ _ _ _ _ _

private theorem germMap_smul {S T : Scheme.{0}} {A : T.Modules} {B : S.Modules} (g : S ⟶ T)
    (φ : A ⟶ (Scheme.Modules.pushforward g).obj B) (y : S)
    (r : T.presheaf.stalk (g y)) (m : St A (g y)) :
    germMap g φ y (r • m) = g.stalkMap y r • germMap g φ y m := by
  obtain ⟨U, hy, s, rfl⟩ := A.presheaf.exists_germ_eq m
  obtain ⟨V, i, hz, a, rfl⟩ := T.presheaf.exists_le_germ_eq r hy
  have e := A.presheaf.germ_res_apply (homOfLE i) (g y) hz s
  rw [← e]
  erw [← PresheafOfModules.germ_smul (R := T.presheaf) A.val]
  erw [germMap_germ g φ y hz (a • (A.presheaf.map (homOfLE i).op s)),
    germMap_germ g φ y hz (A.presheaf.map (homOfLE i).op s)]
  erw [Scheme.Hom.germ_stalkMap_apply]
  exact (congrArg (B.presheaf.germ _ y hz) (Scheme.Modules.Hom.app_smul φ a _)).trans
    (PresheafOfModules.germ_smul (R := S.presheaf) B.val y _ hz _ _)

private def sectionsWithGerm {S : Scheme.{0}} (B : S.Modules) (y : S)
    (P : Submodule (S.presheaf.stalk y) (St B y)) : SheafOfModules.Submodule B where
  obj U := {
    carrier := {s | ∀ h : y ∈ U.unop, B.presheaf.germ U.unop y h s ∈ P}
    zero_mem' h := (map_zero (B.presheaf.germ U.unop y h).hom).symm ▸ P.zero_mem
    add_mem' {s t} hs ht h :=
      (map_add (B.presheaf.germ U.unop y h).hom s t).symm ▸ P.add_mem (hs h) (ht h)
    smul_mem' := fun a s hs h => by
      erw [PresheafOfModules.germ_smul (R := S.presheaf) B.val]
      exact P.smul_mem _ (hs h) }
  map := by
    intro U V i s hs h
    exact (B.presheaf.germ_res_apply i.unop y h s) ▸ hs (i.unop.le h)
  isSheaf := by
    intro U s cover h
    obtain ⟨V, i, hi, hy⟩ := cover y h
    exact (B.presheaf.germ_res_apply i y hy s) ▸ hi hy

private abbrev adjointMap {S T : Scheme.{0}} (g : S ⟶ T) {A : T.Modules} {B : S.Modules}
    (e : (Scheme.Modules.pullback g).obj A ≅ B) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A B) e.hom

-- Sections of a pullback are generated on stalks by germs from the original sheaf.
private theorem mem_of_pullback {S T : Scheme.{0}} (g : S ⟶ T) {A : T.Modules} {B : S.Modules}
    (e : (Scheme.Modules.pullback g).obj A ≅ B) (y : S)
    (P : Submodule (S.presheaf.stalk y) (St B y))
    (hP : ∀ m, germMap g (adjointMap g e) y m ∈ P) (m : St B y) : m ∈ P := by
  let Q := sectionsWithGerm B y P
  let E : S.Modules := Q.toSheafOfModules
  let j : E ⟶ B := Q.ι
  have monic : Mono j := SheafOfModules.Submodule.instMonoι Q
  have epic : Epi j := by
    constructor
    intro N u v huv
    apply (cancel_epi e.hom).mp
    apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A N).injective
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    let t := (adjointMap g e).app U s
    have ht : t ∈ Q.obj (op (g ⁻¹ᵁ U)) := by
      intro hy
      exact germMap_germ g (adjointMap g e) y hy s ▸ hP (A.presheaf.germ U (g y) hy s)
    exact congrArg (fun k : E ⟶ N => k.app (g ⁻¹ᵁ U) (show Γ(E, g ⁻¹ᵁ U) from ⟨t, ht⟩)) huv
  have iso : IsIso j := isIso_of_mono_of_epi j
  obtain ⟨U, hy, s, rfl⟩ := B.presheaf.exists_germ_eq m
  let t := (inv j).app U s
  have ht : j.app U t = s := congrArg (fun k : B ⟶ B => k.app U s) (IsIso.inv_hom_id j)
  rw [← ht]
  exact (show Q.obj (op U) from t).property hy

private theorem coordinate_smul {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (b : Module.Basis Unit R V) (m : V) : b.repr m () • b () = m := by
  simpa using b.sum_repr m

private theorem pullbackGenerator {S T : Scheme.{0}} (g : S ⟶ T) {A : T.Modules} {B : S.Modules}
    (e : (Scheme.Modules.pullback g).obj A ≅ B) (y : S)
    (b : Module.Basis Unit (T.presheaf.stalk (g y)) (St A (g y))) (m : St B y) :
    ∃ r : S.presheaf.stalk y, r • germMap g (adjointMap g e) y (b ()) = m := by
  apply Submodule.mem_span_singleton.mp
  apply mem_of_pullback g e y
  intro a
  apply Submodule.mem_span_singleton.mpr
  exact ⟨g.stalkMap y (b.repr a ()), (germMap_smul ..).symm.trans
    (congrArg (germMap g (adjointMap g e) y) (coordinate_smul b a))⟩

private def specialize {S : Scheme.{0}} (B : S.Modules) {x y : S} (h : x ⤳ y)
    (m : St B y) : St B x := B.presheaf.stalkSpecializes h m

private theorem specialize_smul {S : Scheme.{0}} (B : S.Modules) {x y : S} (h : x ⤳ y)
    (r : S.presheaf.stalk y) (m : St B y) :
    specialize B h (r • m) = S.presheaf.stalkSpecializes h r • specialize B h m := by
  unfold specialize
  obtain ⟨U, hy, s, rfl⟩ := B.presheaf.exists_germ_eq m
  obtain ⟨V, i, hz, a, rfl⟩ := S.presheaf.exists_le_germ_eq r hy
  rw [← B.presheaf.germ_res_apply (homOfLE i) y hz s]
  erw [← PresheafOfModules.germ_smul (R := S.presheaf) B.val]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply B.presheaf hz h,
    TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hz h,
    TopCat.Presheaf.germ_stalkSpecializes_apply B.presheaf hz h]
  exact PresheafOfModules.germ_smul (R := S.presheaf) B.val x V _ _ _

open Scheme.Modules (pullback pushforward pullbackComp pullbackCongr pushforwardComp
  pullbackPushforwardAdjunction)

private theorem genericGerm {S T Z : Scheme.{0}} (i : Z ⟶ S) (g : S ⟶ T) (k : Z ⟶ T)
    (h : i ≫ g = k) {A : T.Modules} {B : S.Modules} {L : Z.Modules}
    (e : (pullback g).obj A ≅ B) (j : (pullback i).obj B ≅ L) (l : (pullback k).obj A ≅ L)
    (hc : (pullback i).map e.hom ≫ j.hom = (pullbackComp i g).hom.app A ≫
      (pullbackCongr h).hom.app A ≫ l.hom) (z : Z) (U : T.Opens) (m : Γ(A, U))
    (hz : k z ∈ U) :
    L.presheaf.germ _ z (h ▸ hz : (i ≫ g) z ∈ U)
        (((pullbackPushforwardAdjunction i).homEquiv B L j.hom).app (g ⁻¹ᵁ U)
          (((pullbackPushforwardAdjunction g).homEquiv A B e.hom).app U m)) =
      L.presheaf.germ _ z hz (((pullbackPushforwardAdjunction k).homEquiv A L l.hom).app U m) := by
  subst k
  apply congrArg (L.presheaf.germ _ z hz)
  let m₁ := ((pullbackPushforwardAdjunction g).unit.app A).app U m
  let m₂ := ((pullbackPushforwardAdjunction (i ≫ g)).unit.app A).app U m
  let V := (i ≫ g) ⁻¹ᵁ U
  have hcomp := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction i)) (pullbackPushforwardAdjunction (i ≫ g))
    (pullbackComp i g).inv A
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at hcomp
  have hu : ((pullbackPushforwardAdjunction i).unit.app ((pullback g).obj A)).app (g ⁻¹ᵁ U) m₁ =
      ((pullbackComp i g).inv.app A).app V m₂ :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ U m) hcomp
  have hn : ((pullbackPushforwardAdjunction i).unit.app B).app (g ⁻¹ᵁ U) (e.hom.app _ m₁) =
      ((pullback i).map e.hom).app V (((pullbackPushforwardAdjunction i).unit.app _).app _ m₁) :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ (g ⁻¹ᵁ U) m₁)
      ((pullbackPushforwardAdjunction i).unit.naturality e.hom)
  change j.hom.app V (((pullbackPushforwardAdjunction i).unit.app B).app _ (e.hom.app _ m₁)) =
    l.hom.app V m₂
  rw [hn, hu]
  change (((pullbackComp i g).inv.app A ≫ (pullback i).map e.hom ≫ j.hom).app V m₂) = _
  rw [hc]
  simp [pullbackCongr]

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))}
  {hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {L : X.left.Modules}
  {M M' : Model K X hK L} {p : NonArchPoint K X}

private def valRing (p : NonArchPoint K X) : ValuationSubring (CompletedResidue K X p.val) where
  toSubring := residueIntegers K X p
  mem_or_inv_mem' a := by
    change ‖a‖ ≤ 1 ∨ ‖a⁻¹‖ ≤ 1
    exact (le_total ‖a‖ 1).imp_right fun h => (norm_inv a).trans_le (inv_le_one_of_one_le₀ h)

private local instance localResidueIntegers (p : NonArchPoint K X) :
    IsLocalRing (residueIntegers K X p) := inferInstanceAs (IsLocalRing (valRing p))

private theorem centre_comp (f : ModelMap M M') (C : Centre M p) (D : Centre M' p) :
    D.map ≫ f.map = C.map := by
  let i := Spec.map (CommRingCat.ofHom (residueIntegers K X p).subtype)
  have dom : IsDominant i := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (residueIntegers K X p).subtype).2
    exact fun a ha => by
      have h : a = 0 := Subtype.ext ha
      exact h ▸ Ideal.zero_mem _
  have reduced (E : Type) [Field E] (O : Subring E) : AlgebraicGeometry.IsReduced (Spec (.of O)) :=
    (affine_isReduced_iff _).2 (inferInstanceAs (_root_.IsReduced O))
  have red : AlgebraicGeometry.IsReduced (Spec (.of (residueIntegers K X p))) :=
    reduced _ (residueIntegers K X p)
  apply ext_of_isDominant_of_isSeparated (f := D.map ≫ f.map) (g := C.map) M.structureMap
    ((Category.assoc ..).trans ((congrArg (D.map ≫ ·) f.base).trans (D.base.trans C.base.symm))) i
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ f.map) D.generic).trans (by
    simpa only [i, Category.assoc, f.generic] using! C.generic.symm))

private abbrev valuedPoint (p : NonArchPoint K X) :=
  Spec.map (CommRingCat.ofHom (localScalarMap K X p.val)) ≫ X.left.fromSpecStalk p.val.schemePoint

private theorem centre_generic (D : Centre M p) :
    Spec.map (CommRingCat.ofHom (residueIntegers K X p).subtype) ≫ D.map =
      valuedPoint p ≫ M.genericMap := by
  refine D.generic.trans ?_
  simp only [valuedPoint, Scheme.fromSpecResidueField, Category.assoc, ← Spec.map_comp_assoc]
  rfl

private theorem centreSpecializes (D : Centre M p) :
    M.genericMap p.val.schemePoint ⤳ D.map (closedPoint (residueIntegers K X p)) := by
  let z := closedPoint (CompletedResidue K X p.val)
  let i := Spec.map (CommRingCat.ofHom (residueIntegers K X p).subtype)
  have h : D.map (i z) = M.genericMap p.val.schemePoint := by
    have eqn := congrArg (fun g : Spec (.of (CompletedResidue K X p.val)) ⟶ M.scheme => g z)
      D.generic
    change D.map (i z) = M.genericMap (X.left.fromSpecResidueField p.val.schemePoint
      (Spec.map (CommRingCat.ofHom (completionUnit K X p.val)) z)) at eqn
    exact eqn.trans (congrArg M.genericMap (X.left.fromSpecResidueField_apply _ _))
  exact h ▸ (specializes_closedPoint (i z)).map D.map.continuous

-- The scalar of a germ at the centre in the completed field factors through its integers.
private theorem centreScalar (D : Centre M p) :
    M.scheme.presheaf.stalkSpecializes (centreSpecializes D) ≫
        M.genericMap.stalkMap p.val.schemePoint ≫ CommRingCat.ofHom (localScalarMap K X p.val) =
      Scheme.stalkClosedPointTo D.map ≫ CommRingCat.ofHom (residueIntegers K X p).subtype := by
  let t := M.scheme.fromSpecStalk (D.map (closedPoint (residueIntegers K X p)))
  let s := M.genericMap.stalkMap p.val.schemePoint
  let c := CommRingCat.ofHom (localScalarMap K X p.val)
  let a := M.scheme.presheaf.stalkSpecializes (centreSpecializes D)
  let b := CommRingCat.ofHom (residueIntegers K X p).subtype
  apply Spec.map_inj.mp
  apply (cancel_mono t).mp
  calc
    Spec.map (a ≫ s ≫ c) ≫ t = Spec.map (s ≫ c) ≫ Spec.map a ≫ t := Spec.map_comp_assoc ..
    _ = Spec.map (s ≫ c) ≫ M.scheme.fromSpecStalk _ :=
      congrArg (Spec.map (s ≫ c) ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _)
    _ = Spec.map c ≫ Spec.map s ≫ M.scheme.fromSpecStalk _ := Spec.map_comp_assoc ..
    _ = Spec.map c ≫ X.left.fromSpecStalk _ ≫ M.genericMap :=
      congrArg (Spec.map c ≫ ·) (Scheme.SpecMap_stalkMap_fromSpecStalk _)
    _ = Spec.map b ≫ D.map := (Category.assoc ..).symm.trans (centre_generic D).symm
    _ = Spec.map b ≫ Spec.map (Scheme.stalkClosedPointTo D.map) ≫ t :=
      congrArg (Spec.map b ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk D.map).symm
    _ = _ := (Spec.map_comp_assoc ..).symm

-- Spell out the two scalar actions so instance search need not unfold the residue field.
private local instance localAlgebra (q : Point K X) :
    Algebra (X.left.presheaf.stalk q.schemePoint) (CompletedResidue K X q) :=
  completedLocalAlgebra K X q

private local instance fibreModule (L : X.left.Modules) (q : Point K X) :
    Module (CompletedResidue K X q) (Fibre K X L q) :=
  TensorProduct.leftModule (R := X.left.presheaf.stalk q.schemePoint)
    (M := CompletedResidue K X q) (N := moduleStalk K X L q)

private def extendGerm {R H E : Type*} [CommSemiring R] [CommSemiring H] [AddCommMonoid E]
    [Module R E] [Algebra R H] (m : E) : H ⊗[R] E := 1 ⊗ₜ[R] m

private theorem extendGerm_smul {R H E : Type*} [CommSemiring R] [CommSemiring H] [AddCommMonoid E]
    [Module R E] [Algebra R H] (a : R) (m : E) :
    extendGerm (H := H) (a • m) = algebraMap R H a • extendGerm (R := R) m := by
  unfold extendGerm
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    smul_eq_mul, mul_one]

private abbrev tensorGerm (q : Point K X) (m : St L q.schemePoint) : Fibre K X L q :=
  @extendGerm (X.left.presheaf.stalk q.schemePoint) (CompletedResidue K X q) (St L q.schemePoint)
    _ _ _ _ (completedLocalAlgebra K X q) m

private def centreValue (D : Centre M p)
    (m : St M.line (D.map (closedPoint (residueIntegers K X p)))) : Fibre K X L p.val :=
  tensorGerm p.val (germMap M.genericMap (adjointMap _ M.genericLine) p.val.schemePoint
      (specialize M.line (centreSpecializes D) m))

private theorem centreValue_smul (D : Centre M p)
    (r : M.scheme.presheaf.stalk (D.map (closedPoint (residueIntegers K X p))))
    (m : St M.line (D.map (closedPoint (residueIntegers K X p)))) :
    centreValue D (r • m) = ((Scheme.stalkClosedPointTo D.map r).val : CompletedResidue K X p.val) •
      centreValue D m := by
  unfold centreValue
  rw [specialize_smul, germMap_smul]
  let a := M.genericMap.stalkMap p.val.schemePoint
    (M.scheme.presheaf.stalkSpecializes (centreSpecializes D) r)
  have scalar : localScalarMap K X p.val a = (Scheme.stalkClosedPointTo D.map r).val :=
    congrArg (fun u => CommRingCat.Hom.hom u r) (centreScalar D)
  rw [← scalar]
  exact @extendGerm_smul _ _ (St L p.val.schemePoint) _ _ _ _ (completedLocalAlgebra K X p.val) a _

private theorem centreValue_germ (D : Centre M p) (U : M.scheme.Opens)
    (hy : D.map (closedPoint (residueIntegers K X p)) ∈ U) (s : Γ(M.line, U)) :
    centreValue D (M.line.presheaf.germ U _ hy s) =
      evaluateSection K X L (pullbackModelSection M s) p.val
        ((centreSpecializes D).mem_open U.2 hy) := by
  unfold centreValue specialize evaluateSection
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply, germMap_germ]
  rfl

private theorem unit_coordinate {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis Unit R V) (v : V) (hv : ∃ r : R, r • v = b ()) : IsUnit (b.repr v ()) := by
  obtain ⟨r, hr⟩ := hv
  apply isUnit_of_dvd_one
  refine ⟨r, ?_⟩
  simpa [mul_comm] using congrArg (fun w => b.repr w ()) hr.symm

private theorem integer_unit_norm {H : Type} [NormedField H] (O : Subring H)
    (hO : ∀ x : O, ‖(x : H)‖ ≤ 1) (r : O) (hr : IsUnit r) : ‖(r : H)‖ = 1 := by
  obtain ⟨u, rfl⟩ := hr
  refine (hO u.val).antisymm ?_
  calc
    (1 : ℝ) = ‖(u.val : H) * ((u⁻¹).val : H)‖ := by
      rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one, norm_one]
    _ = _ := norm_mul ..
    _ ≤ ‖(u.val : H)‖ := mul_le_of_le_one_right (norm_nonneg _) (hO (u⁻¹).val)

private abbrev centrePoint (D : Centre M p) := D.map (closedPoint (residueIntegers K X p))

private theorem value_pulled_frame (f : ModelMap M M') {C : Centre M p} (D : Centre M' p)
    (F : FrameAt M p C) (hy : f.map (centrePoint D) ∈ F.openSet) :
    centreValue D (germMap f.map (adjointMap _ f.line) (centrePoint D) ((F.stalkBasis _ hy) ())) =
      F.fibreBasis () := by
  rw [F.stalkGenerator]
  erw [germMap_germ, centreValue_germ, F.fibreGenerator]
  exact congrArg (tensorGerm (L := L) p.val)
    (genericGerm M'.genericMap f.map M.genericMap f.generic f.line M'.genericLine M.genericLine
      f.line_generic p.val.schemePoint F.openSet F.localSection F.point_mem)

private theorem frame_transition (f : ModelMap M M') {C : Centre M p} {D : Centre M' p}
    (F : FrameAt M p C) (G : FrameAt M' p D) : ∃ c : CompletedResidue K X p.val,
      ‖c‖ = 1 ∧ F.fibreBasis () = c • G.fibreBasis () := by
  let y := centrePoint D
  have hy : f.map y ∈ F.openSet := by
    change (D.map ≫ f.map) _ ∈ F.openSet
    rw [centre_comp f C D]
    exact F.centre_mem _
  let b := F.stalkBasis _ hy
  let b' := G.stalkBasis y (G.centre_mem _)
  let m := germMap f.map (adjointMap _ f.line) y (b ())
  let r := b'.repr m ()
  have hr : IsUnit r := unit_coordinate b' m (pullbackGenerator f.map f.line y b (b' ()))
  let a := Scheme.stalkClosedPointTo D.map r
  refine ⟨a.val, integer_unit_norm (residueIntegers K X p) (fun x => x.property) a
    (hr.map (Scheme.stalkClosedPointTo D.map).hom), ?_⟩
  have hG : centreValue D (b' ()) = G.fibreBasis () := by
    rw [show b' () = _ from G.stalkGenerator y (G.centre_mem _)]
    exact (centreValue_germ D G.openSet (G.centre_mem _) G.localSection).trans G.fibreGenerator.symm
  calc
    F.fibreBasis () = centreValue D m := (value_pulled_frame f D F hy).symm
    _ = centreValue D (r • b' ()) := congrArg (centreValue D) (coordinate_smul b' m).symm
    _ = a.val • G.fibreBasis () := (centreValue_smul D r _).trans (congrArg (a.val • ·) hG)

private theorem coordinate_norm_eq {H V : Type*} [NormedField H] [AddCommMonoid V] [Module H V]
    (b b' : Module.Basis Unit H V) (c : H) (hc : ‖c‖ = 1) (he : b () = c • b' ()) (v : V) :
    ‖b.repr v ()‖ = ‖b'.repr v ()‖ := by
  have eqn := congrArg (fun w => b'.repr w ()) (coordinate_smul b v)
  rw [he] at eqn
  simp [← eqn, norm_mul, hc]

set_option linter.unusedVariables false in
/-- Model metrics are invariant under domination (Yuan–Zhang, arXiv:2105.13587, A.5.1): let $K$ be a
complete non-archimedean normed field, $X$ a $K$-scheme with an $\mathcal{O}_X$-module $L$, and
$\mathcal{M}$, $\mathcal{M}'$ proper flat models of $(X, L)$ of finite presentation over the ring of
integers of $K$, each with a line bundle restricting to $L$, whose total spaces are integral and
projective over the ring of integers. Then for every map of models $\mathcal{M}' \to \mathcal{M}$
compatible with the generic fibres and the line bundles, and for any local frames used to compute
the model norms, the model norms of $\mathcal{M}$ and $\mathcal{M}'$ agree on the fibre of $L$ at
every non-archimedean point of $X$. -/
@[nolint unusedArguments] -- Retain the hypotheses of the frozen statement.
public theorem modelChangeNorm
    (K : Type) [NormedField K] [CompleteSpace K]
    (hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : Over (Spec (.of K))) (L : X.left.Modules)
    (M M' : Model K X hK L) [IsIntegral M.scheme] [IsIntegral M'.scheme]
    (projective : MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity.IsProjective
      M.structureMap)
    (projective' : MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity.IsProjective
      M'.structureMap) (f : ModelMap M M') (F : Frames M) (F' : Frames M') :
    ∀ (p : NonArchPoint K X) (v : Fibre K X L p.val),
      (modelNorm M F p).norm v = (modelNorm M' F' p).norm v := by
  intro p v
  obtain ⟨c, hc, he⟩ := frame_transition f (F.frame p) (F'.frame p)
  exact coordinate_norm_eq (F.frame p).fibreBasis (F'.frame p).fibreBasis c hc he v

end WantedExt.AlgebraicGeometry.IntegralModelMetrics
