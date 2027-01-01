/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# The identity mate and homogeneous naturality of induction units

For the split square we can use induction of the already shifted source
as the underlying target module. The unit at that source has the identity
as its strict mate. To check its normalization we need the unit square
also on nonzero degrees, with the restriction value comparisons inserted.
-/

public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels

namespace MathlibExt.CategoryTheory.DGSplitInductionMate

universe u
variable {k : Type u} [Field k]

set_option backward.isDefEq.respectTransparency false

/-- For an enriched extension of scalars between DG categories over a field,
the degree-zero image of the identity cycle under the chosen adjunction
is the specified unit at each cofibrant source module. -/
theorem identity_mate {A B : DGCat k} {f : A ⟶ B} {R : RestrictionModel f}
    (L : ExtensionModel f R) (M : DGDerivedModules k A) :
    (L.homIso M (L.functor.obj M).obj).hom.f 0 (moduleCycle (𝟙 (L.functor.obj M).obj)) =
      L.unit M := by
  rw [L.hom_formula, moduleCycle, DGFunctor.homEquivDGCycles_id, EnrichedFunctor.dgMap_dgId,
    dgComp_dgId]

variable {A B : DGCat k} {f : A ⟶ B} {T : EnvelopingMap f} {R : RestrictionModel T.functor}
    (L : ExtensionModel T.functor R) {M N : DGDerivedModules k (enveloping A A)}

/-- For induction on enveloping DG categories over a field the unit commutes
pointwise with every degree-`p` morphism of cofibrant source modules. At each
pair of objects and degree `r`, restriction is identified with evaluation at
the two image objects using the specified restriction model. -/
theorem unit_component {p : ℤ} (a : DGHom k p M N) (x : A) (y : Aᵒᵖ) (r : ℤ) :
    (DGFunctor.dgApp k 0 (moduleIndex A A x y) (L.unit M) : Cochain _ _ 0).v r r (add_zero r) ≫
      (restrictionValueIso T R (L.functor.obj M).obj x y).hom.f r ≫
      (DGFunctor.dgApp k p (moduleIndex B B (f.obj x) (op (f.obj y.unop)))
        (L.functor.dgMap p a) : Cochain _ _ p).v r (r + p) rfl =
    (DGFunctor.dgApp k p (moduleIndex A A x y) (a : DGHom k p M.obj N.obj) :
        Cochain _ _ p).v r (r + p) rfl ≫
      (DGFunctor.dgApp k 0 (moduleIndex A A x y) (L.unit N) : Cochain _ _ 0).v
        (r + p) (r + p) (add_zero _) ≫
      (restrictionValueIso T R (L.functor.obj N).obj x y).hom.f (r + p) := by
  have natural := L.source_naturality M N (L.functor.obj N).obj p 0 p a
    (moduleCycle (𝟙 _)) (add_zero _)
  rw [identity_mate, moduleCycle, DGFunctor.homEquivDGCycles_id, dgComp_dgId,
    L.hom_formula] at natural
  have c := congrArg (DGFunctor.dgApp k p (moduleIndex A A x y)) natural
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp] at c
  have v := congrArg (fun z : Cochain _ _ p => z.v r (r + p) rfl) c
  rw [dgComp_v k _ _ _ r r (r + p) (add_zero _) rfl,
    dgComp_v k _ _ _ r (r + p) (r + p) rfl (add_zero _), zero_mul, mul_zero,
    Int.negOnePow_zero, one_smul, one_smul] at v
  have move {K K' J J' : Cochains k} (e : K = K') (d : J = J')
      (b : Cochain K J p) (b' : Cochain K' J' p) (h : HEq b b') :
      (eqToIso e).hom.f r ≫ b'.v r (r + p) rfl =
        b.v r (r + p) rfl ≫ (eqToIso d).hom.f (r + p) := by
    subst K' J'
    cases h
    simp
  have compare (U V : RightModule k (enveloping B B)) (b : DGHom k p U V) :
      (restrictionValueIso T R U x y).hom.f r ≫
        (DGFunctor.dgApp k p (moduleIndex B B (f.obj x) (op (f.obj y.unop))) b :
          Cochain _ _ p).v r (r + p) rfl =
      (DGFunctor.dgApp k p (moduleIndex A A x y) (R.functor.dgMap p b) :
        Cochain _ _ p).v r (r + p) rfl ≫ (restrictionValueIso T R V x y).hom.f (r + p) := by
    have h := R.component_eq U V p b (moduleIndex A A x y)
    change HEq _ (DGFunctor.dgApp k p (op (T.functor.obj (op x, y.unop))) b) at h
    rw [T.object_eq] at h
    exact move _ _ _ _ h
  rw [compare, ← Category.assoc, v, Category.assoc]

end MathlibExt.CategoryTheory.DGSplitInductionMate
