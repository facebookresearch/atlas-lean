/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.TorsorCharts
import MathlibExt.AlgebraicGeometry.FreeSheafCoordinates
public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.AffineAlgebra
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Invariant sections of the permutation module

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and a permutation
action `r : H →* Equiv.Perm (Fin n)`, the quotient module consists of tuples of functions on the
torsor satisfying `h* sⱼ = s_{r(h)⁻¹j}`. On affine opens it is finite projective of rank `n`.
-/

set_option autoImplicit false
noncomputable section

namespace MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ}

/-- The pushforward of the total space’s structure sheaf to the base. -/
public abbrev coeff := (Scheme.Modules.pushforward P.projection.left).obj
  (SheafOfModules.unit P.total.scheme.left.ringCatSheaf)

/-- The endomorphism of the coefficient sheaf induced by a constant translation. -/
@[expose] public def actionOnCoeff (h : H) : coeff P ⟶ coeff P :=
  (Scheme.Modules.pushforward P.projection.left).map
      (SheafOfModules.unitToPushforwardObjUnit (tr P h).left.toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp (tr P h).left P.projection.left).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (tr_over P h)).hom.app _

variable (r : H →* Equiv.Perm (Fin n))

/-- Tuples of sections of the coefficient sheaf. -/
public abbrev tuples := ∏ᶜ fun _ : Fin n ↦ coeff P
/-- The coefficient sheaf indexed by group elements and coordinates. -/
public abbrev relations := ∏ᶜ fun _ : H × Fin n ↦ coeff P

/-- Translate each coefficient in the tuple. -/
@[expose] public def onSource : tuples (n := n) P ⟶ relations (n := n) P :=
  Pi.lift fun hj ↦ Pi.π (fun _ : Fin n ↦ coeff P) hj.2 ≫ actionOnCoeff P hj.1

/-- Permute the indices of the tuple. -/
@[expose] public def onIndex : tuples (n := n) P ⟶ relations (n := n) P :=
  Pi.lift fun hj ↦ Pi.π (fun _ : Fin n ↦ coeff P) ((r hj.1).symm hj.2)

/-- The sheaf of tuples fixed by translation together with the inverse permutation. -/
@[expose] public def invariantModule : P.base.scheme.left.Modules := equalizer (onSource P)
    (onIndex P r)

/-- Projection of an invariant tuple to its specified coordinate. -/
@[expose] public def invariantCoordinate (j : Fin n) : invariantModule P r ⟶ coeff P :=
  equalizer.ι (onSource P) (onIndex P r) ≫ Pi.π _ j

/-- Translation on the coefficient ring permutes the invariant coordinates contragrediently. -/
public theorem translate_coordinate (h : H) (j : Fin n) :
    invariantCoordinate P r j ≫ actionOnCoeff P h = invariantCoordinate P r ((r h).symm j) := by
  let p := (Pi.π (fun _ : H × Fin n ↦ coeff P) (h, j))
  have a : onSource (n := n) P ≫ p = Pi.π _ j ≫ actionOnCoeff P h := Pi.lift_comp_π _ (h, j)
  have b : onIndex P r ≫ p = Pi.π _ ((r h).symm j) := Pi.lift_comp_π _ (h, j)
  have e := equalizer.condition_assoc (onSource P) (onIndex P r) p
  rw [a, b] at e
  exact (Category.assoc _ _ _).trans e

/-- The adjoint of a single coordinate, valued in the structure sheaf upstairs. -/
@[expose] public def evaluation (j : Fin n) :
    (Scheme.Modules.pullback P.projection.left).obj (invariantModule P r) ⟶
      SheafOfModules.unit P.total.scheme.left.ringCatSheaf :=
  ((Scheme.Modules.pullbackPushforwardAdjunction P.projection.left).homEquiv _ _).symm
    (invariantCoordinate P r j)

/-- The map to a finite free sheaf assembled from its coordinate maps. -/
@[expose] public def fromCoords {X : Scheme.{0}} (M : SheafOfModules.{0} X.ringCatSheaf)
    (v : Fin n → (M ⟶ SheafOfModules.unit X.ringCatSheaf)) : M ⟶ SheafOfModules.free (Fin n) :=
  ∑ i : Fin n, v i ≫ SheafOfModules.ιFree i

/-- The canonical evaluation map on the pullback of the descended sheaf. -/
@[expose] public def frameMap : (Scheme.Modules.pullback P.projection.left).obj
    (invariantModule P r) ⟶
    SheafOfModules.free (R := P.total.scheme.left.ringCatSheaf) (Fin n) :=
  fromCoords (X := P.total.scheme.left) _ (evaluation P r)

open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps in
/-- Projection onto a free coordinate recovers the original component map. -/
public theorem fromCoords_coordinate {X : Scheme.{0}} (M : SheafOfModules.{0} X.ringCatSheaf)
    (v : Fin n → (M ⟶ SheafOfModules.unit X.ringCatSheaf)) (j : Fin n) :
    fromCoords M v ≫ freeCoordinate X n j = v j := by
  simp [fromCoords, Preadditive.sum_comp, Category.assoc, ιFree_freeCoordinate, comp_ite]

open scoped TensorProduct

private theorem actualAffineFrame [Finite H] (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) :
    let _finite := (etale_finite P).2
    let A := Γ(P.base.scheme.left, U)
    let B := Γ(P.total.scheme.left, V P U)
    let _scalar : Algebra A B := (P.projection.left.app U).hom.toAlgebra
    let τ := trLinear P U hU
    let M := Affine.fixedTuples τ r
    Module.Finite A M ∧ Module.Projective A M ∧ (∀ q : PrimeSpectrum A, Module.rankAtStalk M q =
      n) ∧
      ∃ e : B ⊗[A] M ≃ₗ[B] (Fin n → B), ∀ b v j, e (b ⊗ₜ[A] v) j = b * v.val j := by
  let groupEnumeration := Fintype.ofFinite H
  let fin := (etale_finite P).2
  let A := Γ(P.base.scheme.left, U)
  let B := Γ(P.total.scheme.left, V P U)
  let scalar : Algebra A B := (P.projection.left.app U).hom.toAlgebra
  let τ := trLinear P U hU
  have ff : Module.FaithfullyFlat A B := chartFaithful P U hU
  have noeth : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨c, hc⟩ := affineTorsorChart P U hU
  have norm (a b : B) (h : H) : c (a ⊗ₜ[A] b) h = a * τ h b :=
    (hc a b h).trans (congrArg (a * ·) (trApp_apply P U h b))
  have mul (h t : H) (b : B) : τ t (τ h b) = τ (h * t) b :=
    ConcreteCategory.congr_hom (trApp_mul P U h t) b
  have one (b : B) : τ 1 b = b := ConcreteCategory.congr_hom (trApp_one P U) b
  obtain ⟨finite, proj, rank⟩ := Affine.finite_projective_rank τ r c norm mul
  exact ⟨finite, proj, rank, Affine.affineFrame τ r c norm mul, Affine.affineFrame_tmul τ r c norm
    mul one⟩

/-- The pushforward action on sections is pullback along the actual translation. -/
public lemma action_coeff_apply (h : H) (U : P.base.scheme.left.Opens)
    (x : Γ(P.total.scheme.left, V P U)) : (actionOnCoeff P h).app U x = trApp P U h x := rfl

private abbrev readAt {X : Scheme.{0}} (U : X.Opens) : X.Modules ⥤ Type :=
  SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙ forget _

private lemma bijective_sectionsPi {X : Scheme.{0}} (U : X.Opens) {I : Type} [Finite I]
    (f : I → X.Modules) :
    Function.Bijective fun x : Γ(∏ᶜ f, U) ↦ fun i ↦ (Pi.π f i).app U x := by
  let F := readAt U
  have hF : PreservesFiniteLimits F := comp_preservesFiniteLimits
    (SheafOfModules.evaluation X.ringCatSheaf (op U) : X.Modules ⥤ _) (forget _)
  let e := asIso (piComparison F f) ≪≫ Types.productIso.{0,0} (fun i ↦ F.obj (f i))
  have norm (x : F.obj (∏ᶜ f)) (i : I) : e.hom x i = (Pi.π f i).app U x :=
    ConcreteCategory.congr_hom (piComparison_comp_π F f i) x
  exact (show (fun x i ↦ (Pi.π f i).app U x) = e.hom from funext fun x ↦ funext fun i ↦
    (norm x i).symm) ▸
    e.toEquiv.bijective

private abbrev tupleRead (U : P.base.scheme.left.Opens) (I : Type)
    (s : Γ(∏ᶜ fun _ : I ↦ coeff P, U))
    (j : I) : Γ(P.total.scheme.left, V P U) := (Pi.π (fun _ : I ↦ coeff P) j).app U s

private theorem sourceRead (U : P.base.scheme.left.Opens) (s : Γ(tuples (n := n) P, U))
    (h : H) (j : Fin n) :
    tupleRead P U (H × Fin n) ((onSource P).app U s) (h, j) = trApp P U h (tupleRead P U
      (Fin n) s j) := by
  have e : onSource (n := n) P ≫ Pi.π _ (h, j) = Pi.π _ j ≫ actionOnCoeff P h := Pi.lift_comp_π _ _
  exact (congrArg (fun m : tuples P ⟶ coeff P ↦ m.app U s) e).trans (action_coeff_apply P h U _)

private theorem indexRead (U : P.base.scheme.left.Opens) (s : Γ(tuples (n := n) P, U))
    (h : H) (j : Fin n) : tupleRead P U (H × Fin n) ((onIndex P r).app U s) (h, j) =
      tupleRead P U (Fin n) s ((r h).symm j) := by
  have e : onIndex P r ≫ Pi.π _ (h, j) = Pi.π _ ((r h).symm j) := Pi.lift_comp_π _ _
  exact congrArg (fun m : tuples P ⟶ coeff P ↦ m.app U s) e

private def sectionMap [Fintype H] [IsFinite P.projection.left] (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    let _scalar := (P.projection.left.app U).hom.toAlgebra
    Γ(invariantModule P r, U) →ₗ[Γ(P.base.scheme.left, U)] Affine.fixedTuples
      (trLinear P U hU) r := by
  let scalar := (P.projection.left.app U).hom.toAlgebra
  let coords : Γ(invariantModule P r, U) →ₗ[Γ(P.base.scheme.left, U)]
    (Fin n → Γ(P.total.scheme.left, V P U)) :=
    LinearMap.pi fun j ↦ ((invariantCoordinate P r j).val.app (op U)).hom
  refine coords.codRestrict _ fun s ↦ ?_
  apply funext
  intro ⟨h, j⟩
  change trApp P U h ((invariantCoordinate P r j).app U s) = (invariantCoordinate P r _).app U s
  refine (action_coeff_apply P h U ((invariantCoordinate P r j).app U s)).symm.trans ?_
  exact congrArg (fun m : invariantModule P r ⟶ coeff P ↦ m.app U s) (translate_coordinate P r h j)

private theorem bijective_sectionMap [Fintype H] [IsFinite P.projection.left]
    (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) : Function.Bijective (sectionMap P r U hU) := by
  let F := readAt U
  have hf : PreservesFiniteLimits F := comp_preservesFiniteLimits
    (SheafOfModules.evaluation _ (op U) : P.base.scheme.left.Modules ⥤ _) (forget _)
  let i := equalizer.ι (onSource P) (onIndex P r)
  have mono : Mono (F.map i) := inferInstanceAs (Mono (F.map (equalizer.ι _ _)))
  have inj := (mono_iff_injective (F.map i)).mp mono
  let scalar := (P.projection.left.app U).hom.toAlgebra
  constructor
  · intro x y h
    apply inj
    apply (bijective_sectionsPi U (fun _ : Fin n ↦ coeff P)).injective
    exact congrArg Subtype.val h
  · intro x
    obtain ⟨s, hs⟩ := (bijective_sectionsPi U (fun _ : Fin n ↦ coeff P)).surjective x.val
    have compat : F.map (onSource P) s = F.map (onIndex P r) s := by
      apply (bijective_sectionsPi U (fun _ : H × Fin n ↦ coeff P)).injective
      funext ⟨h, j⟩
      change tupleRead P U (H × Fin n) ((onSource P).app U s) (h, j) =
        tupleRead P U (H × Fin n) ((onIndex P r).app U s) (h, j)
      rw [sourceRead, indexRead]
      change tupleRead P U (Fin n) s = _ at hs
      rw [show tupleRead P U (Fin n) s j = x.val j from congrFun hs j, hs]
      exact congrFun x.property (h, j)
    obtain ⟨y, hy, _⟩ := Types.unique_of_type_equalizer _ _
      (isLimitOfHasEqualizerOfPreservesLimit F (onSource P) (onIndex P r)) s compat
    refine ⟨y, Subtype.ext ?_⟩
    change tupleRead P U (Fin n) (F.map i y) = _
    rw [hy]
    exact hs

/-- On each affine open the invariant sections are finite projective of rank `n`, and
scalar extension to the total space evaluates them as free tuples. -/
public theorem sectionAffineFrame [Finite H] (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) :
    let A := Γ(P.base.scheme.left, U)
    let B := Γ(P.total.scheme.left, V P U)
    let _scalar := (P.projection.left.app U).hom.toAlgebra
    let M := Γ(invariantModule P r, U)
    Module.Finite A M ∧ Module.Projective A M ∧ (∀ q : PrimeSpectrum A, Module.rankAtStalk M q =
      n) ∧
      ∃ e : B ⊗[A] M ≃ₗ[B] (Fin n → B), ∀ b s j, e (b ⊗ₜ[A] s) j = b * (show B from
        (invariantCoordinate P r j).app U s) := by
  let groupEnumeration := Fintype.ofFinite H
  let fin := (etale_finite P).2
  let A := Γ(P.base.scheme.left, U)
  let B := Γ(P.total.scheme.left, V P U)
  let scalar := (P.projection.left.app U).hom.toAlgebra
  let M := Γ(invariantModule P r, U)
  let f := LinearEquiv.ofBijective _ (bijective_sectionMap P r U hU)
  obtain ⟨hfin, hproj, hrank, e, he⟩ := actualAffineFrame P r U hU
  refine ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,
    Module.Projective.of_equiv f.symm, ?_, (TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl B B) f) ≪≫ₗ e, ?_⟩
  · intro q
    exact (congrFun (Module.rankAtStalk_eq_of_equiv f) q).trans (hrank q)
  · intro b s j
    exact he b (f s) j

end MotivicPermutationDescent
