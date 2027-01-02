/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Shuffle
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.GradedSplit

/-!
# Relative shuffle with a native module

For a shuffle algebra functor over a commutative ring, the first normalized simplicial
module carries a right shuffle action. Given a native cofibrant module with action
equivariantly identified with the left shuffle action on the normalized second factor,
any natural levelwise bilinear pairing induces a cochain map on the balanced tensor.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_braid tensor_d)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming tensor_map → tensorMap_apply
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming pair → tensorBilin
open HomologicalComplex.Hom (isoApp)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {p q i j : ℤ}

/-- Normalization of the identity is the identity by `HomologicalComplex.extendMap_id`. -/
theorem Moore.map_id (X : SimplicialObject (ModuleCat.{u} k)) : Moore.map (𝟙 X) = 𝟙 _ := by
  unfold Moore.map
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.extendMap_id]
  rfl

namespace Family

/-- A simplicial module map linear over the simplicial algebra in each degree. -/
structure Hom (U V : Family R) where
  val : U.val ⟶ V.val
  linear : ∀ n (a : R.obj n) (x : U.val.obj n), val.app n (a • x) = a • val.app n x

variable (N : ShuffleAlgebraFunctor k)

/-- For a simplicial module over a simplicial commutative algebra, use the specified shuffle
algebra functor's complex isomorphism to give its normalization a right action of the
coefficient DG algebra. -/
def right (U : Family R) :
    normalizeModule U.val ⊗ (N.functor.obj R).X ⟶ normalizeModule U.val :=
  (𝟙 _ ⊗ₘ (N.model R).complexIso.hom) ≫ U.left.transpose.shuffle N

/-- Given a shuffle algebra functor and a simplicial module, the right action on homogeneous
inputs of degrees `p,q` with `p+q = j` applies the chosen complex isomorphism to the
coefficient and then the transposed scalar shuffle. -/
theorem right_apply (U : Family R) (h : p + q = j)
    (x : (normalizeModule U.val).X p) (a : (N.functor.obj R).X.X q) :
    (U.right N).f j (tensorElement _ _ h x a) =
    (U.left.transpose.shuffle N).f j
      (tensorElement _ _ h x ((N.model R).complexIso.hom.f _ a)) := by
  rw [right, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply]
  rfl

private theorem regular_product (h : p + q = j) (a : (N.functor.obj R).X.X p)
    (b : (N.functor.obj R).X.X q) :
    ((regular R).left.shuffle N).f j
      (tensorElement _ _ h ((N.model R).complexIso.hom.f _ a) ((N.model R).complexIso.hom.f _ b)) =
    (N.model R).complexIso.hom.f _ (multiplyHomogeneous (N.functor.obj R) a b h) := by
  rw [Pairing.shuffle_regular, Pairing.product, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [tensorMap_apply, (isoApp (N.model R).complexIso p).hom_inv_id_apply,
    (isoApp (N.model R).complexIso q).hom_inv_id_apply]
  rfl

/-- For a shuffle algebra functor, acting on the normalized identity of the regular simplicial
module by a homogeneous coefficient returns its image under the specified complex isomorphism. -/
theorem regular_right_id (a : (N.functor.obj R).X.X p) :
    ((regular R).right N).f p (tensorElement _ _ (zero_add p)
      ((N.model R).complexIso.hom.f 0 (dgId k (vertex (N.functor.obj R)))) a) =
    (N.model R).complexIso.hom.f p a := by
  have hm : multiplyHomogeneous (N.functor.obj R) a (dgId k (vertex (N.functor.obj R)))
      (add_zero p) = a :=
    (endomorphism_multiply (vertex (N.functor.obj R)) a _ _).trans (dgComp_dgId k
      (X := vertex (N.functor.obj R)) (Y := vertex (N.functor.obj R)) a)
  erw [right_apply N (regular R), Pairing.shuffle_transpose,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]
  erw [tensor_braid, zero_mul, Int.negOnePow_zero, one_smul, regular_product, hm]

/-- For any shuffle algebra functor the right shuffle action on every normalized simplicial
module over the given simplicial commutative algebra is associative. -/
theorem right_assoc (U : Family R) :
    Balanced.RightAssociative (N.functor.obj R) (U.right N) := by
  intro p q r i j t h e w x a b
  have hm : dgComp k a b e = multiplyHomogeneous (N.functor.obj R) a b e :=
    (endomorphism_multiply (vertex (N.functor.obj R)) a b e).symm
  rw [right_apply, right_apply, right_apply, hm, ← regular_product]
  exact U.left.transpose.shuffle_balance N h e w _ _ _

/-- For a shuffle algebra functor, the normalization of a simplicial map linear over the
algebra in each degree intertwines the two right shuffle actions. -/
theorem Hom.right_linear (f : Hom U V) :
    Balanced.RightLinear (U.right N) (V.right N) (Moore.map f.val) := by
  have h := U.left.transpose.shuffle_natural N V.left.transpose f.val (𝟙 _) f.val
    (fun n x a => f.linear n a x)
  rw [Moore.map_id] at h
  intro p q j e x a
  rw [right_apply, right_apply]
  exact Pairing.square_apply h e x _

end Family

/-- A cofibrant native module with a chosen action model and an identification
with a normalized module intertwining the action and the scalar shuffle. -/
structure Coefficients (N : ShuffleAlgebraFunctor k) (V : Family R) where
  M : DGDerivedModules k (algebraCategory (N.functor.obj R))
  L : ActionModel _ (vertex (N.functor.obj R)) M.obj
  e : value _ (vertex (N.functor.obj R)) M.obj ≅ normalizeModule V.val
  act : ∀ {p q j : ℤ} (h : p + q = j) (a : (N.functor.obj R).X.X p)
    (y : (value _ (vertex (N.functor.obj R)) M.obj).X q),
    e.hom.f j (L.map.f j (tensorElement _ _ h a y)) =
      (V.left.shuffle N).f j (tensorElement _ _ h ((N.model R).complexIso.hom.f p a) (e.hom.f q y))

namespace Coefficients

variable {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

/-- Given a shuffle functor and a cofibrant module identified equivariantly with the normalized
second factor, its identification intertwines the native action switched by braiding with the
right shuffle action. -/
theorem right_linear : Balanced.RightLinear (rightAction _ _ P.L) (V.right N) P.e.hom := by
  intro p q j h x a
  let M := value _ (vertex (N.functor.obj R)) P.M.obj
  let S := (N.functor.obj R).X
  change P.e.hom.f j (((β_ M S).hom ≫ P.L.map).f j (tensorElement M S h x a)) =
    (V.right N).f j (tensorElement (normalizeModule V.val) S h (P.e.hom.f p x) a)
  dsimp only [M, S]
  rw [Family.right_apply, Pairing.shuffle_transpose,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_braid, map_zsmul_unit,
    map_zsmul_unit, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_braid,
    map_zsmul_unit]
  exact congrArg (fun z => (p * q).negOnePow • z) (P.act (by omega : q + p = j) a x)

/-- For a shuffle functor and equivariantly identified cofibrant coefficients `P`, tensor the
normalized first factor over the coefficient algebra with `P.M`. -/
abbrev tensor (U : Family R) := Balanced.obj (U.right N) P.L.map

/-- Given a shuffle functor and equivariantly identified cofibrant coefficients, a simplicial
map linear over the algebra in every degree induces a map of balanced tensors via normalization
of the first factor. -/
def map {U' : Family R} (f : U.Hom U') : P.tensor U ⟶ P.tensor U' :=
  Balanced.mapLeft (S := (N.functor.obj R).X) P.L.map (Moore.map f.val) (f.right_linear N)

/-- For a shuffle functor and equivariantly identified cofibrant coefficients, a natural
levelwise bilinear pairing gives a normalized pairing balanced against the native action. -/
def relative (b : Pairing U V W) :
    Balanced.Pairing (U.right N) P.L.map (normalizeModule W.val) where
  map {p q t} h := ((tensorBilin _ _ h).compl₂ (P.e.hom.f q).hom).compr₂
    ((b.shuffle N).f t).hom
  balance := by
    intro t p q r i j h e w x a y
    change (b.shuffle N).f t (tensorElement _ _ w
        ((U.right N).f i (tensorElement _ _ h x a)) (P.e.hom.f r y)) =
      (b.shuffle N).f t (tensorElement _ _ _ x
        (P.e.hom.f j (P.L.map.f j (tensorElement _ _ e a y))))
    rw [P.act, Family.right_apply]
    exact b.shuffle_balance N h e w _ _ _
  comm {p q j} h x y := by
    have hh := ConcreteCategory.congr_hom ((b.shuffle N).comm j (j + 1))
      (tensorElement _ _ h x (P.e.hom.f q y))
    have hy := ConcreteCategory.congr_hom (P.e.hom.comm q (q + 1)) y
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hy
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensor_d h rfl, map_add,
      map_zsmul_unit, hy] at hh
    exact hh

/-- Given a shuffle functor, equivariantly identified cofibrant coefficients and a natural
levelwise bilinear pairing, the relative map on balanced generators of degrees `p,q` with
`p+q = j` applies the identification in the second factor and then the ordinary shuffle. -/
theorem relative_pair (b : Pairing U V W) (h : p + q = j)
    (x : (normalizeModule U.val).X p) (y : (value _ _ P.M.obj).X q) :
    (P.relative b).lift.f j (Balanced.pair (U.right N) P.L.map h x y) =
      (b.shuffle N).f j (tensorElement _ _ h x (P.e.hom.f q y)) :=
  Balanced.Pairing.lift_pair _ _ _ _

/-- Given a shuffle functor and equivariantly identified cofibrant coefficients, suppose a
levelwise linear simplicial map of first inputs and a simplicial map of outputs intertwine two
natural bilinear pairings in every degree. They induce a commuting square of relative shuffles. -/
theorem relative_natural {U' W' : Family R} (b : Pairing U V W) (c : Pairing U' V W')
    (f : U.Hom U') (g : W.val ⟶ W'.val)
    (h : ∀ n (x : U.val.obj n) (y : V.val.obj n),
      g.app n (b.app n x y) = c.app n (f.val.app n x) y) :
    (P.relative b).lift ≫ Moore.map g = P.map f ≫ (P.relative c).lift := by
  have he := b.shuffle_natural N c f.val (𝟙 _) g h
  rw [Moore.map_id] at he
  ext1 t
  apply Balanced.hom_ext (U.right N) P.L.map
  intro p q e x y
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, relative_pair, map, Balanced.mapLeft_pair, relative_pair]
  exact Pairing.square_apply he e x _

end Coefficients
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
