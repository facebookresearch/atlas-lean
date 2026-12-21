/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Monoidal reconstruction of zero-differential complexes

The native tensor of two complexes with zero differentials again has zero differentials.
For any additive grading type and complex shape with tensor signs, the existing equivalence
between graded objects and zero-differential complexes is therefore strong monoidal. This uses
the native tensor coproducts and their preservation hypotheses, including infinite degree
diagonals. No homology, flatness, or finite-diagonal assumption enters the construction.

In particular, a graded algebra object reconstructs as a monoid in integer cochain complexes
with its original degree objects and zero differentials. Multiplication and the unit are
transported by the native monoidal functor machinery.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace HomologicalComplex.ZeroDifferential.Monoidal

variable {I : Type w} [AddMonoid I] [DecidableEq I]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [Preadditive V] [HasZeroObject V]
  [(curriedTensor V).Additive] [∀ X : V, ((curriedTensor V).obj X).Additive]
  {c : ComplexShape I} [c.TensorSigns]

omit [HasZeroObject V] in
private theorem first_differential_zero {K L : HomologicalComplex V c}
    [HasTensor K L] (hK : ZeroDifferential K) (p q n : I) :
    mapBifunctor.d₁ K L (curriedTensor V) c p q n = 0 := by
  by_cases hp : c.Rel p (c.next p)
  · rw [mapBifunctor.d₁_eq' K L (curriedTensor V) c hp q n,
      hK p (c.next p), Functor.map_zero, zero_app, zero_comp, smul_zero]
  · exact mapBifunctor.d₁_eq_zero K L (curriedTensor V) c p q n hp

omit [HasZeroObject V] in
private theorem second_differential_zero {K L : HomologicalComplex V c}
    [HasTensor K L] (hL : ZeroDifferential L) (p q n : I) :
    mapBifunctor.d₂ K L (curriedTensor V) c p q n = 0 := by
  by_cases hq : c.Rel q (c.next q)
  · rw [mapBifunctor.d₂_eq' K L (curriedTensor V) c p hq n,
      hL q (c.next q), Functor.map_zero, zero_comp, smul_zero]
  · exact mapBifunctor.d₂_eq_zero K L (curriedTensor V) c p q n hq

omit [HasZeroObject V] in
/-- In a preadditive monoidal category V, the native tensor of two zero-differential
complexes in c has zero differentials. Only the actual coproduct defining that tensor
is needed; the grading I may have infinite degree diagonals. -/
theorem tensor_zero {K L : HomologicalComplex V c} [HasTensor K L]
    (hK : ZeroDifferential K) (hL : ZeroDifferential L) :
    ZeroDifferential (tensorObj K L) := by
  intro i j
  change (mapBifunctor K L (curriedTensor V) c).d i j = 0
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := K) (K₂ := L)
    (F := curriedTensor V) (c := c)
  intro p q hpq
  change ιMapBifunctor K L (curriedTensor V) c p q i hpq ≫
    (mapBifunctor K L (curriedTensor V) c).d i j = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, first_differential_zero hK, second_differential_zero hL, zero_add]
  exact (CategoryTheory.Limits.comp_zero).symm

/-- The native tensor unit in any shape c with tensor signs is concentrated in degree
zero, and consequently has zero differentials. -/
theorem unit_zero : ZeroDifferential (tensorUnit V c) := by
  intro i j
  change ((HomologicalComplex.single V c 0).obj (𝟙_ V)).d i j = 0
  simp only [single_obj_d]

variable [∀ X Y : GradedObject I V, GradedObject.HasTensor X Y]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).obj X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) ((curriedTensor V).flip.obj X)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject I V, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject I V, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I V, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

local instance : MonoidalCategory (GradedObject I V) := GradedObject.monoidalCategory

/-- Under the native tensor coproduct and preservation hypotheses on V, the full
subcategory of zero-differential complexes in c is closed under its tensor and unit. -/
instance objects_isMonoidal : (objects V c).IsMonoidal where
  prop_unit := unit_zero
  prop_tensor _ _ hK hL := tensor_zero hK hL

/-- The actual degree-forgetting functor on zero-differential complexes is strong
monoidal, using the native monoidal data induced on HomologicalComplex V c. -/
instance degrees_monoidal : (degrees V c).Monoidal := by
  letI : (HomologicalComplex.forget V c).Monoidal :=
    CategoryTheory.Monoidal.fromInducedMonoidal (HomologicalComplex.forget V c)
      (HomologicalComplex.Monoidal.inducingFunctorData V c)
  change ((objects V c).ι ⋙ HomologicalComplex.forget V c).Monoidal
  infer_instance

/-- The existing raw reconstruction of I-graded objects into zero-differential
complexes is strong monoidal, as the inverse of the actual degree equivalence.
The only tensor assumptions are the native coproduct and preservation premises above. -/
instance fromGraded_monoidal : (fromGraded V c).Monoidal := by
  let e := gradedEquivalence V c
  letI : e.inverse.Monoidal := degrees_monoidal
  exact e.symm.inverseMonoidal

/-- Reconstruct a graded object as a complex with zero differentials, using its
original degree objects. The resulting functor to HomologicalComplex V c is strong
monoidal for any additive index I and shape c with native tensor signs. -/
instance zeroDifferentialFunctor_monoidal :
    (zeroDifferentialFunctor (C := V) c).Monoidal := by
  change ((fromGraded V c) ⋙ (objects V c).ι).Monoidal
  infer_instance

/-- The retained raw-reconstruction name uses the monoidal structure on the
canonical zero-differential functor. -/
@[deprecated zeroDifferentialFunctor_monoidal (since := "2026-12-03")]
abbrev ofGradedFunctor_monoidal : (zeroDifferentialFunctor (C := V) c).Monoidal :=
  zeroDifferentialFunctor_monoidal

/-- The degree-forgetting functor has the identity tensor comparison on every degree,
because both its factors use the native identity comparison on tensor degree objects. -/
@[simp]
theorem degrees_delta_apply (K L : Complexes V c) (i : I) :
    (Functor.OplaxMonoidal.δ (degrees V c) K L) i = 𝟙 ((K.obj ⊗ L.obj).X i) := by
  change (𝟙 _ ≫ 𝟙 _) = 𝟙 _
  exact Category.id_comp _

/-- The reconstructed tensor comparison is literally the identity on each native
tensor degree object. This is obtained from the monoidal degree equivalence, whose
counit components on graded objects are identities. -/
@[simp]
theorem zeroDifferentialFunctor_mu_f (X Y : GradedObject I V) (i : I) :
    (Functor.LaxMonoidal.μ (zeroDifferentialFunctor (C := V) c) X Y).f i = 𝟙 ((X ⊗ Y) i) := by
  let E := (gradedEquivalence V c).symm
  letI instDegreesMono : E.functor.Monoidal := degrees_monoidal
  letI instFromGradedMono : E.inverse.Monoidal := E.inverseMonoidal
  letI instEquivalenceMono : E.IsMonoidal := by infer_instance
  have hμi := congrArg
    (fun f : E.functor.obj (E.inverse.obj X ⊗ E.inverse.obj Y) ⟶ X ⊗ Y => f i)
    (E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y)
  change (Functor.LaxMonoidal.μ (fromGraded V c) X Y).hom.f i ≫ 𝟙 ((X ⊗ Y) i) =
    (Functor.OplaxMonoidal.δ (degrees V c) (E.inverse.obj X) (E.inverse.obj Y)) i ≫
      (GradedObject.Monoidal.tensorHom (𝟙 X) (𝟙 Y)) i at hμi
  have hId : (GradedObject.Monoidal.tensorHom (𝟙 X) (𝟙 Y)) i = 𝟙 ((X ⊗ Y) i) :=
    congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => f i)
      (GradedObject.Monoidal.id_tensorHom_id X Y)
  have hδ : (Functor.OplaxMonoidal.δ (degrees V c)
      (E.inverse.obj X) (E.inverse.obj Y)) i = 𝟙 ((X ⊗ Y) i) :=
    degrees_delta_apply (E.inverse.obj X) (E.inverse.obj Y) i
  have hcomp : (Functor.LaxMonoidal.μ (fromGraded V c) X Y).hom.f i ≫
      𝟙 ((X ⊗ Y) i) = 𝟙 ((X ⊗ Y) i) :=
    hμi.trans ((congrArg₂
      (fun (f g : (X ⊗ Y) i ⟶ (X ⊗ Y) i) => f ≫ g) hδ hId).trans
        (Category.id_comp _))
  have hi : (Functor.LaxMonoidal.μ (fromGraded V c) X Y).hom.f i =
      𝟙 ((X ⊗ Y) i) :=
    (Category.comp_id _).symm.trans hcomp
  change (𝟙 _ ≫ (Functor.LaxMonoidal.μ (fromGraded V c) X Y).hom.f i) = 𝟙 _
  rw [Category.id_comp]
  exact hi

/-- The raw tensor comparison is the identity on each degree tensor object. -/
@[deprecated zeroDifferentialFunctor_mu_f (since := "2026-12-03")]
abbrev ofGradedFunctor_mu_f := @zeroDifferentialFunctor_mu_f

/-- The inverse tensor comparison of raw reconstruction is also the identity on
each degree. It follows from the native inverse law and the preceding component law. -/
@[simp]
theorem zeroDifferentialFunctor_delta_f (X Y : GradedObject I V) (i : I) :
    (Functor.OplaxMonoidal.δ (zeroDifferentialFunctor (C := V) c) X Y).f i = 𝟙 ((X ⊗ Y) i) := by
  let F := zeroDifferentialFunctor (C := V) c
  have h := congrArg
    (fun f : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y => f.f i)
    (Functor.Monoidal.μ_δ F X Y)
  dsimp only [F] at h
  change (Functor.LaxMonoidal.μ (zeroDifferentialFunctor (C := V) c) X Y).f i ≫
    (Functor.OplaxMonoidal.δ (zeroDifferentialFunctor (C := V) c) X Y).f i = 𝟙 ((X ⊗ Y) i) at h
  rw [zeroDifferentialFunctor_mu_f] at h
  exact (Category.id_comp _).symm.trans h

/-- The raw inverse tensor comparison is the identity on each degree tensor object. -/
@[deprecated zeroDifferentialFunctor_delta_f (since := "2026-12-03")]
abbrev ofGradedFunctor_delta_f := @zeroDifferentialFunctor_delta_f

/-- Transport a monoid in I-graded objects to a monoid in zero-differential complexes
of shape c. This is the native mapMon of the raw strong monoidal reconstruction; it
imposes no homology or commutativity condition on the monoid. -/
def monoidFunctor : Mon (GradedObject I V) ⥤ Mon (HomologicalComplex V c) :=
  (zeroDifferentialFunctor (C := V) c).mapMon

/-- The reconstructed monoid has exactly the original degree object at every i : I. -/
@[simp]
theorem monoidFunctor_obj_X (A : Mon (GradedObject I V)) (i : I) :
    ((monoidFunctor (c := c)).obj A).X.X i = A.X i := rfl

/-- Every differential of the reconstructed graded monoid is zero. -/
@[simp]
theorem monoidFunctor_obj_d (A : Mon (GradedObject I V)) (i j : I) :
    ((monoidFunctor (c := c)).obj A).X.d i j = 0 := rfl

/-- A graded monoid morphism reconstructs with the same degreewise underlying maps. -/
@[simp]
theorem monoidFunctor_map_f {A B : Mon (GradedObject I V)} (f : A ⟶ B) (i : I) :
    ((monoidFunctor (c := c)).map f).hom.f i = f.hom i := rfl

end HomologicalComplex.ZeroDifferential.Monoidal
