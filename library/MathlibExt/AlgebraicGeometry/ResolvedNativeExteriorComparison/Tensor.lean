/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Unit
public import Mathlib.RingTheory.Flat.Basic

/-!
# The levelwise tensor of simplicial modules

For modules over a simplicial commutative algebra, tensor each term over its algebra
and keep the original simplicial module structure over the commutative base ring.
The semilinear restrictions induce base-linear tensor maps. Tensoring on the right
preserves levelwise surjections and, for a levelwise flat right factor, injections
and exact pairs. Given a shuffle functor and a native cofibrant module identified
equivariantly with the normalized second factor, the comparison is an isomorphism
for the regular first factor.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial TensorProduct

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W Z : Family R}
    {n m : SimplexCategoryᵒᵖ}

namespace Family

/-- A restriction map with its scalar homomorphism. -/
def restrict (U : Family R) (f : n ⟶ m) :
    U.val.obj n →ₛₗ[(R.map f).hom.toRingHom] U.val.obj m where
  toFun := U.val.map f
  map_add' := map_add _
  map_smul' := U.map_smul f

/-- The levelwise R-linear map underlying a simplicial module morphism. -/
def Hom.app (f : U.Hom V) (n : SimplexCategoryᵒᵖ) :
    U.val.obj n →ₗ[R.obj n] V.val.obj n where
  toFun := f.val.app n
  map_add' := map_add _
  map_smul' := f.linear n

/-- Restriction of a tensor in the simplicial direction via `TensorProduct.map`. -/
def tensorRestrict (U V : Family R) (f : n ⟶ m) :
    U.val.obj n ⊗[R.obj n] V.val.obj n →ₗ[k] U.val.obj m ⊗[R.obj m] V.val.obj m where
  toFun := TensorProduct.map (U.restrict f) (V.restrict f)
  map_add' := map_add _
  map_smul' a x := by
    rw [← IsScalarTower.algebraMap_smul (R.obj n), map_smulₛₗ]
    change (R.map f).hom (algebraMap k (R.obj n) a) • _ = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
    rfl

/-- Restriction is computed on both factors of a pure tensor by `TensorProduct.map_tmul`. -/
theorem tensorRestrict_tmul (f : n ⟶ m) (x : U.val.obj n) (y : V.val.obj n) :
    U.tensorRestrict V f (x ⊗ₜ[R.obj n] y) =
      U.val.map f x ⊗ₜ[R.obj m] V.val.map f y :=
  TensorProduct.map_tmul _ _ _ _

/-- The simplicial k-module of levelwise relative tensors. -/
def tensorVal (U V : Family R) : SimplicialObject (ModuleCat.{u} k) where
  obj n := ModuleCat.of k (U.val.obj n ⊗[R.obj n] V.val.obj n)
  map f := ModuleCat.ofHom (U.tensorRestrict V f)
  map_id n := by
    ext x
    change U.tensorRestrict V (𝟙 n) x = x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [tensorRestrict_tmul, U.val.map_id, V.val.map_id]; rfl
    | add x y hx hy => rw [map_add, hx, hy]
  map_comp {n m l} f g := by
    ext x
    change U.tensorRestrict V (f ≫ g) x = U.tensorRestrict V g (U.tensorRestrict V f x)
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tensorRestrict_tmul, tensorRestrict_tmul, tensorRestrict_tmul,
        U.val.map_comp, V.val.map_comp]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- For two simplicial module families over a simplicial commutative `k`-algebra `R`, take the
levelwise tensor product over `R` with its simplicial `k`-module and scalar towers. -/
def tensor (U V : Family R) : Family R where
  val := U.tensorVal V
  mod n := inferInstanceAs (Module (R.obj n) (U.val.obj n ⊗[R.obj n] V.val.obj n))
  tower n := inferInstanceAs (IsScalarTower k (R.obj n) (U.val.obj n ⊗[R.obj n] V.val.obj n))
  map_smul f a x := map_smulₛₗ (TensorProduct.map (U.restrict f) (V.restrict f)) a x

/-- For two simplicial module families over a simplicial commutative algebra, the natural
bilinear pairing sending two elements in the same degree to their pure tensor. -/
def tmul (U V : Family R) : Pairing U V (U.tensor V) where
  app n := TensorProduct.mk (R.obj n) _ _
  natural f x y := tensorRestrict_tmul f x y

/-- In a given degree of the levelwise tensor of two simplicial module families, a property
true on pure tensors and closed under addition holds for every tensor by
`TensorProduct.inductionOn`. -/
@[elab_as_elim] theorem tensor_induction {C : (U.tensor V).val.obj n → Prop}
    (z : (U.tensor V).val.obj n)
    (tmul : ∀ (x : U.val.obj n) (y : V.val.obj n), C ((U.tmul V).app n x y))
    (add : ∀ x y, C x → C y → C (x + y)) : C z :=
  TensorProduct.inductionOn (R := R.obj n) (M := U.val.obj n) (N := V.val.obj n)
    (motive := C) z tmul add

/-- A natural levelwise bilinear pairing over a simplicial commutative algebra induces a
simplicial module map from the relative tensor via `TensorProduct.lift` restricted to the
base ring. -/
def lift (b : Pairing U V W) : (U.tensor V).Hom W where
  val :=
    { app := fun n => ModuleCat.ofHom ((TensorProduct.lift (b.app n)).restrictScalars k)
      naturality := by
        intro n m f
        ext z
        induction z using tensor_induction with
        | tmul x y =>
          rw [ModuleCat.comp_apply, ModuleCat.comp_apply, (U.tmul V).natural]
          exact (b.natural f x y).symm
        | add x y hx hy => rw [map_add, map_add, hx, hy] }
  linear n a x := _root_.map_smul (TensorProduct.lift (b.app n)) a x

/-- For a natural levelwise bilinear pairing, the induced map from the relative tensor takes a
pure tensor to the pairing of the two inputs by `TensorProduct.lift.tmul`. -/
theorem lift_tmul (b : Pairing U V W) (x : U.val.obj n) (y : V.val.obj n) :
    (lift b).val.app n ((U.tmul V).app n x y) = b.app n x y :=
  TensorProduct.lift.tmul (f' := b.app n) x y

/-- Apply a simplicial map linear over the algebra in each degree to the first factor of a
levelwise tensor via `LinearMap.rTensor`. -/
def Hom.tensor (f : U.Hom V) (W : Family R) : (U.tensor W).Hom (V.tensor W) where
  val :=
    { app := fun n => ModuleCat.ofHom (((f.app n).rTensor (W.val.obj n)).restrictScalars k)
      naturality := by
        intro n m l
        ext z
        induction z using tensor_induction with
        | tmul x y =>
          rw [ModuleCat.comp_apply, ModuleCat.comp_apply, (U.tmul W).natural]
          change (V.tmul W).app m (f.val.app m (U.val.map l x)) (W.val.map l y) =
            (V.tensor W).val.map l ((V.tmul W).app n (f.val.app n x) y)
          rw [(V.tmul W).natural]
          exact congrArg (fun v => (V.tmul W).app m v (W.val.map l y))
            (ConcreteCategory.congr_hom (f.val.naturality l) x)
        | add x y hx hy => rw [map_add, map_add, hx, hy] }
  linear n a x := _root_.map_smul ((f.app n).rTensor (W.val.obj n)) a x

/-- For a simplicial map linear over the algebra in each degree, tensoring on the right applies
that map to the first input of every pure tensor by `LinearMap.rTensor_tmul`. -/
theorem Hom.tensor_tmul (f : U.Hom V) (x : U.val.obj n) (y : W.val.obj n) :
    (f.tensor W).val.app n ((U.tmul W).app n x y) =
      (V.tmul W).app n (f.val.app n x) y :=
  LinearMap.rTensor_tmul (W.val.obj n) (f.app n) y x

/-- Flatness at each simplicial degree over that degree of the algebra. -/
def Flat (V : Family R) : Prop := ∀ n, Module.Flat (R.obj n) (V.val.obj n)

/-- A levelwise injection remains so when the second factor is levelwise flat,
by `Module.Flat.rTensor_preserves_injective_linearMap`. -/
theorem Hom.tensor_injective (f : U.Hom V) (h : W.Flat)
    (hf : ∀ n, Function.Injective (f.val.app n)) (n) :
    Function.Injective ((f.tensor W).val.app n) := by
  have := h n
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := W.val.obj n) (f.app n) (hf n)

/-- A levelwise surjection stays surjective under levelwise tensoring,
by `LinearMap.rTensor_surjective`. -/
theorem Hom.tensor_surjective (f : U.Hom V) (W : Family R)
    (hf : ∀ n, Function.Surjective (f.val.app n)) (n) :
    Function.Surjective ((f.tensor W).val.app n) :=
  LinearMap.rTensor_surjective (W.val.obj n) (g := f.app n) (hf n)

/-- A levelwise exact pair stays exact when the second factor is flat at
each level, by `Module.Flat.rTensor_exact`. -/
theorem Hom.tensor_exact (f : U.Hom V) (g : V.Hom Z) (h : W.Flat)
    (he : ∀ n, Function.Exact (f.val.app n).hom (g.val.app n).hom) (n) :
    Function.Exact ((f.tensor W).val.app n).hom ((g.tensor W).val.app n).hom := by
  have := h n
  exact Module.Flat.rTensor_exact (W.val.obj n) (f := f.app n) (g := g.app n) (he n)

end Family
namespace Coefficients

variable {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

/-- Given a shuffle algebra functor and a cofibrant module equivariantly identified with the
normalized second factor, the relative shuffle from the native balanced tensor to the
normalized levelwise tensor for a simplicial first factor. -/
def comparison (U : Family R) : P.tensor U ⟶ normalizeModule (U.tensor V).val :=
  (P.relative (U.tmul V)).lift

/-- Given a shuffle algebra functor and equivariantly identified cofibrant coefficients,
composing the comparison with the normalized map induced by a natural levelwise bilinear
pairing gives its relative shuffle. -/
theorem comparison_lift (b : Pairing U V W) :
    P.comparison U ≫ Moore.map (Family.lift b).val = (P.relative b).lift := by
  have h := (U.tmul V).shuffle_natural N b (𝟙 _) (𝟙 _) (Family.lift b).val
    (fun _ x y => Family.lift_tmul b x y)
  rw [Moore.map_id, Moore.map_id] at h
  ext1 t
  apply Balanced.hom_ext (U.right N) P.L.map
  intro p q e x y
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, comparison, relative_pair, relative_pair]
  exact Pairing.square_apply h e x _

/-- Given a shuffle algebra functor and equivariantly identified cofibrant coefficients, a
levelwise linear simplicial map of first factors induces a commuting comparison square. -/
theorem comparison_natural (f : U.Hom W) :
    P.comparison U ≫ Moore.map (f.tensor V).val = P.map f ≫ P.comparison W :=
  P.relative_natural _ _ f _ (fun _ x y => f.tensor_tmul x y)

private lemma scalar_bijective (V : Family R) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((Family.lift V.left).val.app n) :=
  (TensorProduct.lid (R.obj n) (V.val.obj n)).bijective

/-- Given a shuffle algebra functor and a cofibrant module equivariantly identified with the
normalized second factor, the comparison at the regular first factor is an isomorphism by the
relative scalar shuffle and `TensorProduct.lid`. -/
theorem comparison_regular : IsIso (P.comparison (Family.regular R)) := by
  let g := Moore.map (Family.lift V.left).val
  have hg (t : ℤ) : IsIso (g.f t) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨Moore.map_injective _ (fun n => (scalar_bijective V n).1) t,
      Moore.map_surjective _ (fun n => (scalar_bijective V n).2) t⟩
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  have : IsIso (P.comparison (Family.regular R) ≫ g) := by
    rw [comparison_lift]
    exact P.regular_isIso
  have he : (P.comparison (Family.regular R) ≫ g) ≫ inv g =
      P.comparison (Family.regular R) := by simp
  rw [← he]
  infer_instance

end Coefficients
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
