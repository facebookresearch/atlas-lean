/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RightVFiltrationModels
import MathlibExt.AlgebraicGeometry.RightDifferentialCoefficientModels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The graded operators of a rational V-filtration of a right D-module

Let `N` be a right module over the finite-order differential operators, with a rational
V-filtration `V` along `t = 0`. The right actions of `∂`, `t` and the Euler operator `∂t + a` on
`N` induce morphisms `grV^a ⟶ grV^(a-1)`, `grV^a ⟶ grV^(a+1)` and `grV^a ⟶ grV^a` of sheaves of
modules over the coefficient sheaf. Each sends the class of a section `s` of `V^a` to the class of
the image of `s` under the original right action.

## Main definition

* `actual_right_graded_v_operators`: the three families of graded operators, with their values on
  all section lifts.

The V-filtration, its graded pieces and the normalization of the graded operators are those of
`MathlibExt.AlgebraicGeometry.RightVFiltrationModels`, which records their source.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace WantedExt.AlgebraicGeometry.RightHodgeSourceRequests

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.DifferentialOperatorSheaves
open MathlibExt.AlgebraicGeometry.DifferentialOperatorScalars hiding underlyingO
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightCoordinateDifferentials
open MathlibExt.AlgebraicGeometry.RightDifferentialCoefficientModels
open MathlibExt.AlgebraicGeometry.RightVFiltrationModels

/-! ### The operators on all opens and their commutators with functions -/

section Operators

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M]
  {O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k} (C : CoordinateDerivation k M O)

/-- Restriction to a smaller open commutes with forming multiplication operators. -/
private theorem restrictFinite_scalarFinite {U W : Opens M} (h : W ≤ U) (f : O.obj (op U)) :
    restrictFinite k M O h (scalarFinite k M O U f) =
      scalarFinite k M O W ((O.map (homOfLE h).op).hom f) :=
  (congrArg (fun g ↦ g.hom f) ((scalarPresheafMap k M O).naturality (homOfLE h).op)).symm

/-- Multiplication by the coordinate `t`, as one operator on all opens. -/
private def coordinateOperator : NaturalOperator k M O where
  operator := coordinateFinite k M O C
  restriction U W h := by
    rw [coordinateFinite, restrictFinite_scalarFinite, C.restrictFunction, coordinateFinite]

/-- The right Euler operator `∂t + c`, as one operator on all opens. -/
private def eulerOperator (c : k) : NaturalOperator k M O where
  operator U := eulerFinite k M O C U c
  restriction U W h := by
    refine ((restrictFinite k M O h).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact ((restrictFinite k M O h).map_mul _ _).trans
        (congrArg₂ (· * ·) ((partialOperator k M O C).restriction U W h)
          ((coordinateOperator C).restriction U W h))
    · rw [restrictFinite_scalarFinite, AlgHom.commutes]

/-- The Leibniz rule `[∂, f] = ∂(f)`. -/
private theorem partial_commutator (U : Opens M) (f : O.obj (op U)) :
    partialFinite k M O C U * scalarFinite k M O U f -
        scalarFinite k M O U f * partialFinite k M O C U =
      scalarFinite k M O U (C.derivative U f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext W
  apply LinearMap.ext
  intro x
  have hf : (O.map (homOfLE W.property).op).hom (C.derivative U f) =
      C.derivative W.val ((O.map (homOfLE W.property).op).hom f) :=
    LinearMap.congr_fun (C.restrictDerivative U W.val W.property) f
  change C.derivative W.val ((O.map (homOfLE W.property).op).hom f * x) -
      (O.map (homOfLE W.property).op).hom f * C.derivative W.val x =
    (O.map (homOfLE W.property).op).hom (C.derivative U f) * x
  rw [hf, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The coordinate commutes with functions. -/
private theorem coordinate_commutator (U : Opens M) (f : O.obj (op U)) :
    coordinateFinite k M O C U * scalarFinite k M O U f -
      scalarFinite k M O U f * coordinateFinite k M O C U = 0 := by
  rw [coordinateFinite, ← RingHom.map_mul, ← RingHom.map_mul, mul_comm, sub_self]

/-- The commutator `[∂t + c, f] = ∂(f)t`. -/
private theorem euler_commutator (U : Opens M) (c : k) (f : O.obj (op U)) :
    eulerFinite k M O C U c * scalarFinite k M O U f -
        scalarFinite k M O U f * eulerFinite k M O C U c =
      scalarFinite k M O U (C.derivative U f) * coordinateFinite k M O C U := by
  have hT := coordinate_commutator C U f
  have hS : scalarFinite k M O U (algebraMap k (O.obj (op U)) c) * scalarFinite k M O U f =
      scalarFinite k M O U f * scalarFinite k M O U (algebraMap k (O.obj (op U)) c) := by
    rw [← RingHom.map_mul, ← RingHom.map_mul, mul_comm]
  rw [← partial_commutator, eulerFinite]
  linear_combination (norm := noncomm_ring) partialFinite k M O C U * hT + hS

end Operators

/-! ### The right action on sections -/

section Action

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M]
  {O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k}
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]

/-- The right action of an operator given on all opens commutes with restriction. -/
private theorem map_rightAct (P : NaturalOperator k M O) (N : RightModule k M O)
    {U W : Opens M} (h : W ≤ U) (s : N.val.obj (op U)) :
    N.val.map (homOfLE h).op (rightAct k M O N U (P.operator U) s) =
      rightAct k M O N W (P.operator W) (N.val.map (homOfLE h).op s) := by
  rw [← P.restriction U W h]
  refine (N.val.map_smul (homOfLE h).op _ s).trans (congrArg (· • _) ?_)
  exact (congrArg (fun g ↦ g.hom (MulOpposite.op (P.operator U)))
    ((toSheafify (Opens.grothendieckTopology M) (rightOperatorPresheaf k M O)).naturality
      (homOfLE h).op)).symm

/-- The right action on a fixed section, as an additive map of the operator. -/
private def rightActHom (N : RightModule k M O) (U : Opens M) (s : N.val.obj (op U)) :
    finiteOperatorRing k M O U →+ N.val.obj (op U) where
  toFun P := rightAct k M O N U P s
  map_zero' := by
    simp only [rightAct, rightOperatorValue, MulOpposite.op_zero, map_zero, zero_smul]
  map_add' P Q := by
    simp only [rightAct, rightOperatorValue, MulOpposite.op_add, map_add, add_smul]

/-- A function acts on the underlying `O`-module of `N` by the right action of its
multiplication operator. -/
private theorem coefficientValue_smul (N : RightModule k M O) (U : Opens M) (f : O.obj (op U))
    (s : ((underlyingO k M O).obj N).val.obj (op U)) :
    coefficientValue k M O U f • s = rightAct k M O N U (scalarFinite k M O U f) s :=
  congrArg (fun r ↦ r • (show N.val.obj (op U) from s)) (rightScalar_value k M O U f)

/-- The sections of a subsheaf `A` of `F` that a morphism `φ` from `A` sends to zero, as a
subsheaf of `F`. -/
private def kernelSubmodule {F G : SheafOfModules.{0} (coefficientSheaf k M O)} (A : F.Submodule)
    (φ : A.toSheafOfModules ⟶ G) : F.Submodule where
  obj U := (LinearMap.ker (φ.val.app U).hom).map (A.obj U).subtype
  map {U W} f := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨A.toSheafOfModules.val.map f s, ?_, rfl⟩
    exact (PresheafOfModules.naturality_apply φ.val f s).trans
      ((congrArg (G.val.map f) (LinearMap.mem_ker.mp hs)).trans (map_zero (G.val.map f).hom))
  isSheaf U s hs := by
    have hA : s ∈ A.obj U := by
      refine A.isSheaf s ((Opens.grothendieckTopology M).superset_covering ?_ hs)
      rintro W f ⟨t, -, ht⟩
      change F.val.map f.op s ∈ A.obj (op W)
      exact Set.mem_of_eq_of_mem ht.symm t.property
    refine ⟨⟨s, hA⟩, G.isSheaf.isSeparated _ _ hs _ _ ?_, rfl⟩
    rintro W f ⟨t, ht, hts⟩
    have : A.toSheafOfModules.val.map f.op ⟨s, hA⟩ = t := Subtype.ext hts.symm
    exact ((PresheafOfModules.naturality_apply φ.val f.op _).symm.trans
      ((congrArg (φ.val.app (op W)) this).trans (LinearMap.mem_ker.mp ht))).trans
        (map_zero (G.val.map f.op).hom).symm

end Action

/-! ### Operators compatible with the V-filtration act on its graded pieces -/

section Graded

variable {k : Type} [CommRing k] [Algebra ℚ k] {M : Type} [TopologicalSpace M]
  {O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k}
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  {C : CoordinateDerivation k M O} {N : RightModule k M O} (V : RationalVFiltration k M O C N)

private theorem mem_termAbove {a b : ℚ} (h : a < b) {U : Opens M} {s : N.val.obj (op U)}
    (hs : s ∈ (V.term b).toSubmodule.obj (op U)) :
    s ∈ (termAbove k M O C N V a).toSubmodule.obj (op U) :=
  le_iSup (fun c : {c : ℚ // a < c} ↦ V.term c.val) ⟨b, h⟩ (op U) hs

private theorem rightAct_scalar_mem {a : ℚ} {U : Opens M} (f : O.obj (op U))
    {s : N.val.obj (op U)} (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    rightAct k M O N U (scalarFinite k M O U f) s ∈ (V.term a).toSubmodule.obj (op U) := by
  rw [← coefficientValue_smul]
  exact ((V.term a).toSubmodule.obj (op U)).smul_mem _ hs

/-- The right action of `P` maps `V^a` into `V^b` and `V^c` into `V^(>b)` for `c > a`, and commutes
with functions on `V^a` modulo `V^(>b)`. -/
private structure ActsOnGraded (P : NaturalOperator k M O) (a b : ℚ) : Prop where
  mem : ∀ (U : Opens M) (s : N.val.obj (op U)), s ∈ (V.term a).toSubmodule.obj (op U) →
    rightAct k M O N U (P.operator U) s ∈ (V.term b).toSubmodule.obj (op U)
  mem_above : ∀ c : ℚ, a < c → ∀ (U : Opens M) (s : N.val.obj (op U)),
    s ∈ (V.term c).toSubmodule.obj (op U) →
      rightAct k M O N U (P.operator U) s ∈ (termAbove k M O C N V b).toSubmodule.obj (op U)
  commutator : ∀ (U : Opens M) (f : O.obj (op U)) (s : N.val.obj (op U)),
    s ∈ (V.term a).toSubmodule.obj (op U) →
      rightAct k M O N U (P.operator U * scalarFinite k M O U f -
          scalarFinite k M O U f * P.operator U) s ∈
        (termAbove k M O C N V b).toSubmodule.obj (op U)

private theorem partial_actsOnGraded (a : ℚ) :
    ActsOnGraded V (partialOperator k M O C) a (a - 1) where
  mem := V.partialAction a
  mem_above c hc U s hs := mem_termAbove V (sub_lt_sub_right hc 1) (V.partialAction c U s hs)
  commutator U f s hs := by
    rw [show (partialOperator k M O C).operator U = partialFinite k M O C U from rfl,
      partial_commutator]
    exact mem_termAbove V (sub_one_lt a) (rightAct_scalar_mem V _ hs)

private theorem coordinate_actsOnGraded (a : ℚ) :
    ActsOnGraded V (coordinateOperator C) a (a + 1) where
  mem := V.coordinateAction a
  mem_above c hc U s hs := mem_termAbove V (add_lt_add_left hc 1) (V.coordinateAction c U s hs)
  commutator U f s _ := by
    rw [show (coordinateOperator C).operator U = coordinateFinite k M O C U from rfl,
      coordinate_commutator]
    exact Set.mem_of_eq_of_mem (map_zero (rightActHom N U s)) (zero_mem _)

private theorem euler_mem (c : k) {a : ℚ} {U : Opens M} {s : N.val.obj (op U)}
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) :
    rightAct k M O N U (eulerFinite k M O C U c) s ∈ (V.term a).toSubmodule.obj (op U) := by
  have h := V.coordinateAction (a - 1) U _ (V.partialAction a U s hs)
  rw [sub_add_cancel, ← right_partial_coordinate] at h
  exact Set.mem_of_eq_of_mem (map_add (rightActHom N U s) _ _)
    (add_mem h (rightAct_scalar_mem V _ hs))

private theorem euler_actsOnGraded (a : ℚ) (c : k) :
    ActsOnGraded V (eulerOperator C c) a a where
  mem _ _ := euler_mem V c
  mem_above _ hb _ _ hs := mem_termAbove V hb (euler_mem V c hs)
  commutator U f s hs := by
    rw [show (eulerOperator C c).operator U = eulerFinite k M O C U c from rfl,
      euler_commutator, rightAct_mul]
    exact mem_termAbove V (lt_add_one a) (V.coordinateAction a U _ (rightAct_scalar_mem V _ hs))

/-- The right action of `P` as a map of sheaves of abelian groups `V^a ⟶ V^b`. -/
private def actionMap {P : NaturalOperator k M O} {a b : ℚ} (h : ActsOnGraded V P a b) :
    (V.term a).toSheafOfModules.val.presheaf ⟶ (V.term b).toSheafOfModules.val.presheaf where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun s : (V.term a).toSubmodule.obj U ↦
      (⟨rightAct k M O N U.unop (P.operator U.unop) s.val, h.mem U.unop s.val s.property⟩ :
        (V.term b).toSubmodule.obj U))
    (fun s t ↦ Subtype.ext (smul_add (rightOperatorValue k M O U.unop (P.operator U.unop))
      (show N.val.obj U from s.val) t.val)))
  naturality U W f := by
    ext s
    exact Subtype.ext (map_rightAct P N f.unop.le s.val).symm

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- Sections of `V^a` that differ by a section of `V^(>a)` have the same class in `grV^a`. -/
private theorem gradedProjection_congr {a : ℚ} {U : Opens M} {s t : N.val.obj (op U)}
    (hs : s ∈ (V.term a).toSubmodule.obj (op U)) (ht : t ∈ (V.term a).toSubmodule.obj (op U))
    (h : s - t ∈ (termAbove k M O C N V a).toSubmodule.obj (op U)) :
    ((gradedProjection k M O C N V a).val.app (op U)).hom ⟨s, hs⟩ =
      ((gradedProjection k M O C N V a).val.app (op U)).hom ⟨t, ht⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  exact LinearMap.congr_fun (congrArg (fun g ↦ (g.val.app (op U)).hom)
    (cokernel.condition (vStep k M O C N V a))) ⟨s - t, h⟩

/-- The right action of `P` as an `O`-linear map `V^a ⟶ grV^b`. -/
private def toGraded {P : NaturalOperator k M O} {a b : ℚ} (h : ActsOnGraded V P a b) :
    (V.term a).toSheafOfModules ⟶ gradedV k M O C N V b :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective
      (toSheafify (Opens.grothendieckTopology M) (coefficientPresheaf k M O))
      (gradedV k M O C N V b).isSheaf).symm
    (PresheafOfModules.homMk
      (actionMap V h ≫ (PresheafOfModules.toPresheaf _).map (gradedProjection k M O C N V b).val)
      (fun ⟨U⟩ f s ↦ by
        refine Eq.trans ?_ (map_smul ((gradedProjection k M O C N V b).val.app (op U)).hom
          (coefficientValue k M O U f) ⟨_, h.mem U s.val s.property⟩)
        refine (gradedProjection_congr V
          (((V.term b).toSubmodule.obj (op U)).smul_mem _ (h.mem U s.val s.property))
          (h.mem U _ (((V.term a).toSubmodule.obj (op U)).smul_mem
            (coefficientValue k M O U f) s.property)) ?_).symm
        rw [coefficientValue_smul, coefficientValue_smul, ← rightAct_mul, ← rightAct_mul]
        exact Set.mem_of_eq_of_mem (map_sub (rightActHom N U s.val) _ _).symm
          (h.commutator U f s.val s.property)))⟩

/-- The map `V^a ⟶ grV^b` induced by `P` vanishes on `V^(>a)`. -/
private theorem vStep_toGraded {P : NaturalOperator k M O} {a b : ℚ} (h : ActsOnGraded V P a b) :
    vStep k M O C N V a ≫ toGraded V h = 0 := by
  have hle : termAbove k M O C N V a ≤ kernelSubmodule (V.term a) (toGraded V h) := by
    refine iSup_le fun c ⟨U⟩ s hs ↦ ?_
    have hs' : s ∈ (V.term a).toSubmodule.obj (op U) := V.decreasing c.property.le (op U) hs
    refine ⟨⟨s, hs'⟩, (gradedProjection_congr V (h.mem U s hs') (zero_mem _) ?_).trans
      (map_zero ((gradedProjection k M O C N V b).val.app (op U)).hom), rfl⟩
    rw [sub_zero]
    exact h.mem_above c.val c.property U s hs
  ext U s
  obtain ⟨t, ht, hts⟩ := hle U s.property
  exact (congrArg ((toGraded V h).val.app U).hom (Subtype.ext hts.symm)).trans
    (LinearMap.mem_ker.mp ht)

/-- The right action of `P` as an `O`-linear map `grV^a ⟶ grV^b`. -/
private def gradedMap {P : NaturalOperator k M O} {a b : ℚ} (h : ActsOnGraded V P a b) :
    gradedV k M O C N V a ⟶ gradedV k M O C N V b :=
  cokernel.desc (vStep k M O C N V a) (toGraded V h) (vStep_toGraded V h)

/-- The graded map induced by `P` sends the class of `s` to the class of the image of `s`. -/
private theorem gradedMap_projection {P : NaturalOperator k M O} {a b : ℚ}
    (h : ActsOnGraded V P a b) {U : Opens M} (s : (V.term a).toSheafOfModules.val.obj (op U))
    (t : (V.term b).toSheafOfModules.val.obj (op U))
    (hst : ((V.term b).ι.val.app (op U)).hom t =
      rightAct k M O N U (P.operator U) (((V.term a).ι.val.app (op U)).hom s)) :
    ((gradedMap V h).val.app (op U)).hom
        (((gradedProjection k M O C N V a).val.app (op U)).hom s) =
      ((gradedProjection k M O C N V b).val.app (op U)).hom t :=
  (congrArg (fun g ↦ (g.val.app (op U)).hom s)
    (cokernel.π_desc _ (toGraded V h) (vStep_toGraded V h))).trans
    (congrArg ((gradedProjection k M O C N V b).val.app (op U)).hom (Subtype.ext hst.symm))

end Graded

/-- The original t, partial and right Euler actions descend to their actual native V-cokernels. -/
def actual_right_graded_v_operators (k : Type) [CommRing k] [Algebra ℚ k]
    (M : Type) [TopologicalSpace M] (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
    [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
    [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
    [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
    (C : CoordinateDerivation k M O) (N : RightModule k M O)
    (V : RationalVFiltration k M O C N) : GradedVOperators k M O C N V where
  partialMap a := gradedMap V (partial_actsOnGraded V a)
  coordinateMap a := gradedMap V (coordinate_actsOnGraded V a)
  eulerMap a := ⟨gradedMap V (euler_actsOnGraded V a (algebraMap ℚ k a))⟩
  partial_normal a _ := gradedMap_projection V (partial_actsOnGraded V a)
  coordinate_normal a _ := gradedMap_projection V (coordinate_actsOnGraded V a)
  euler_normal a _ := gradedMap_projection V (euler_actsOnGraded V a (algebraMap ℚ k a))

end WantedExt.AlgebraicGeometry.RightHodgeSourceRequests
