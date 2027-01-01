/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Pairing
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Balanced

/-!
# The signed shuffle of a simplicial pairing

Given a shuffle algebra functor and a natural levelwise bilinear pairing over a simplicial
commutative algebra, multiplication in a presentation gives a shuffle map on normalized
modules. Any simplicial maps realizing the pairing by multiplication give the same
formula after composition with the normalized output map.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open scoped Simplicial
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_ext tensor_assoc)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming tensor_map → tensorMap_apply
open HomologicalComplex.Hom (isoApp)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k}
    {X Y : SimplicialObject (ModuleCat.{u} k)} {Z : Cochains k}

/-- To compare maps on the tensor of two normalized modules it suffices to
compare them on tensors of degrees `-p` and `-q` for natural numbers `p` and `q`. -/
theorem Moore.tensor_hom_ext {f g : normalizeModule X ⊗ normalizeModule Y ⟶ Z}
    (h : ∀ (p q : ℕ) (x : (normalizeModule X).X (-(p : ℤ)))
      (y : (normalizeModule Y).X (-(q : ℤ))),
      f.f (-((p + q : ℕ) : ℤ)) (tensorElement _ _ (by omega) x y) =
        g.f (-((p + q : ℕ) : ℤ)) (tensorElement _ _ (by omega) x y)) : f = g := by
  ext1 t
  apply tensor_ext
  intro i j e x y
  by_cases hi : 0 < i
  · simp [Moore.pos hi x, tensorElement]
  by_cases hj : 0 < j
  · simp [Moore.pos hj y, tensorElement]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -(p : ℤ) := ⟨(-i).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = -(q : ℤ) := ⟨(-j).toNat, by omega⟩
  obtain rfl : t = -((p + q : ℕ) : ℤ) := by omega
  exact h p q x y

namespace Family

/-- The regular simplicial module over the simplicial commutative algebra `R`. -/
def regular (R : SAlg k) : Family R where
  val := R ⋙ toModules k
  mod n := inferInstanceAs (Module (R.obj n) (R.obj n))
  tower n := inferInstanceAs (IsScalarTower k (R.obj n) (R.obj n))
  map_smul f a x := map_mul (R.map f).hom a x

/-- The pairing given by the levelwise left action. -/
def left (U : Family R) : Pairing (regular R) U U where
  app n := LinearMap.lsmul (R.obj n) (U.val.obj n)
  natural f a x := U.map_smul f a x

end Family

namespace Pairing

variable {U V W : Family R} (b : Pairing U V W) (N : ShuffleAlgebraFunctor k)

/-- Transpose of a levelwise pairing. -/
def transpose : Pairing V U W where
  app n := (b.app n).flip
  natural f y x := b.natural f x y

/-- The shuffle product on the normalized module of a simplicial algebra, through
the given model isomorphism. -/
def product (A : SAlg k) :
    normalizeModule (A ⋙ toModules k) ⊗ normalizeModule (A ⋙ toModules k) ⟶
      normalizeModule (A ⋙ toModules k) :=
  ((N.model A).complexIso.inv ⊗ₘ (N.model A).complexIso.inv) ≫ MonObj.mul ≫
    (N.model A).complexIso.hom

private lemma product_apply (A : SAlg k) (p q : ℕ)
    (x : (normalizeModule (A ⋙ toModules k)).X (-(p : ℤ)))
    (y : (normalizeModule (A ⋙ toModules k)).X (-(q : ℤ))) :
    Moore.incl (A ⋙ toModules k) (p + q) ((product N A).f _
      (tensorElement _ _ (by omega) x y)) =
      rawShuffle A p q (Moore.incl _ p x) (Moore.incl _ q y) := by
  simp only [product, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply]
  have h := (N.model A).product p q ((N.model A).complexIso.inv.f _ x)
    ((N.model A).complexIso.inv.f _ y)
  erw [(isoApp (N.model A).complexIso (-(p : ℤ))).inv_hom_id_apply x,
    (isoApp (N.model A).complexIso (-(q : ℤ))).inv_hom_id_apply y] at h
  exact h

/-- For a shuffle algebra functor and a natural levelwise bilinear pairing of simplicial
modules, use multiplication in a presentation of the pairing to define its normalized
shuffle map. -/
def shuffle : normalizeModule U.val ⊗ normalizeModule V.val ⟶ normalizeModule W.val :=
  (Moore.map b.presentation.i ⊗ₘ Moore.map b.presentation.j) ≫ product N b.presentation.A ≫
    Moore.map b.presentation.π

private lemma coeff {A : SAlg k} (i : U.val ⟶ A ⋙ toModules k)
    (j : V.val ⟶ A ⋙ toModules k) (l : W.val ⟶ A ⋙ toModules k)
    (h : ∀ n (x : U.val.obj n) (y : V.val.obj n),
      (show A.obj n from i.app n x) * (show A.obj n from j.app n y) = l.app n (b.app n x y))
    (p q : ℕ) (x : (normalizeModule U.val).X (-(p : ℤ)))
    (y : (normalizeModule V.val).X (-(q : ℤ))) :
    Moore.incl (A ⋙ toModules k) (p + q) ((product N A).f _
      (tensorElement _ _ (by omega) ((Moore.map i).f _ x) ((Moore.map j).f _ y))) =
      l.app _ (∑ s : Shuffle p q, (-1 : k) ^ inversions s •
        b.app _ (U.val.map (leftProjection s).op (Moore.incl _ p x))
          (V.val.map (rightProjection s).op (Moore.incl _ q y))) := by
  rw [product_apply, Moore.incl_map, Moore.incl_map, map_sum]
  unfold rawShuffle
  apply Finset.sum_congr rfl
  intro s _
  erw [← NatTrans.naturality_apply i (leftProjection s).op,
    ← NatTrans.naturality_apply j (rightProjection s).op, h, map_smul]

/-- Given a shuffle algebra functor and a natural levelwise bilinear pairing, the coefficient
of the shuffle of inputs in degrees `-p,-q` for natural `p,q` is the signed sum of pairings of
their simplicial pullbacks in degree `p+q`, with signs counting right-before-left inversions. -/
theorem shuffle_apply (p q : ℕ) (x : (normalizeModule U.val).X (-(p : ℤ)))
    (y : (normalizeModule V.val).X (-(q : ℤ))) :
    Moore.incl W.val (p + q) ((b.shuffle N).f _ (tensorElement _ _ (by omega) x y)) =
      ∑ s : Shuffle p q, (-1 : k) ^ inversions s •
        b.app _ (U.val.map (leftProjection s).op (Moore.incl _ p x))
          (V.val.map (rightProjection s).op (Moore.incl _ q y)) := by
  simp only [shuffle, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply,
    Moore.incl_map]
  rw [b.coeff N _ _ _ b.presentation.mul, b.presentation.retract]

/-- For a shuffle algebra functor, suppose simplicial module maps from both inputs and the
output into a simplicial commutative algebra carry a natural bilinear pairing to multiplication
in every degree. After normalization the same maps carry its shuffle to the model product. -/
theorem shuffle_product {A : SAlg k} (i : U.val ⟶ A ⋙ toModules k)
    (j : V.val ⟶ A ⋙ toModules k) (l : W.val ⟶ A ⋙ toModules k)
    (h : ∀ n (x : U.val.obj n) (y : V.val.obj n),
      (show A.obj n from i.app n x) * (show A.obj n from j.app n y) = l.app n (b.app n x y)) :
    b.shuffle N ≫ Moore.map l = (Moore.map i ⊗ₘ Moore.map j) ≫ product N A := by
  apply Moore.tensor_hom_ext
  intro p q x y
  apply Moore.incl_injective _ (p + q)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply, Moore.incl_map,
    shuffle_apply]
  exact (b.coeff N i j l h p q x y).symm

/-- For a shuffle algebra functor, simplicial module maps on both inputs and the output
intertwining two natural bilinear pairings in every degree also intertwine their shuffles after
normalization. -/
theorem shuffle_natural {U' V' W' : Family R} (c : Pairing U' V' W')
    (i : U.val ⟶ U'.val) (j : V.val ⟶ V'.val) (l : W.val ⟶ W'.val)
    (h : ∀ n (x : U.val.obj n) (y : V.val.obj n),
      l.app n (b.app n x y) = c.app n (i.app n x) (j.app n y)) :
    b.shuffle N ≫ Moore.map l = (Moore.map i ⊗ₘ Moore.map j) ≫ c.shuffle N := by
  apply Moore.tensor_hom_ext
  intro p q x y
  apply Moore.incl_injective _ (p + q)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply, Moore.incl_map,
    shuffle_apply, map_sum, map_smul, h, ← NatTrans.naturality_apply]

/-- For a simplicial commutative algebra and a shuffle algebra functor, the shuffle of the
regular scalar action agrees with the product of the supplied algebra model transported through
its complex isomorphism. -/
theorem shuffle_regular (R : SAlg k) :
    (Family.regular R).left.shuffle N = product N R := by
  apply Moore.tensor_hom_ext
  intro p q x y
  apply Moore.incl_injective _ (p + q)
  rw [shuffle_apply]
  exact (product_apply N R p q x y).symm

private theorem product_comm (A : SAlg k) :
    (β_ _ _).hom ≫ product N A = product N A := by
  unfold product
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
    ← Category.assoc (β_ _ _).hom, (N.model A).commutative]

private theorem inject_output (t : ℤ) :
    Function.Injective ((Moore.map b.presentation.l).f t) :=
  Moore.map_injective _ (fun n => Function.LeftInverse.injective
    (g := b.presentation.π.app n) (b.presentation.retract n)) t

/-- For a shuffle algebra functor and a natural levelwise bilinear pairing of simplicial
modules, transposing the pairing precomposes its shuffle with the cochain braiding, including
its Koszul sign. -/
theorem shuffle_transpose :
    b.transpose.shuffle N = (β_ _ _).hom ≫ b.shuffle N := by
  have ht := b.transpose.shuffle_product N b.presentation.j b.presentation.i b.presentation.l
    (fun n y x => (mul_comm _ _).trans (b.presentation.mul n x y))
  have he : b.transpose.shuffle N ≫ Moore.map b.presentation.l =
      ((β_ _ _).hom ≫ b.shuffle N) ≫ Moore.map b.presentation.l := by
    rw [ht, Category.assoc, b.shuffle_product N _ _ _ b.presentation.mul,
      ← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc, product_comm]
  ext t x
  exact b.inject_output t (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he t) x)

private lemma product_assoc (A : SAlg k)
    {p q r i j t : ℤ} (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : (normalizeModule (A ⋙ toModules k)).X p)
    (y : (normalizeModule (A ⋙ toModules k)).X q)
    (z : (normalizeModule (A ⋙ toModules k)).X r) :
    (product N A).f t (tensorElement _ _ w ((product N A).f i (tensorElement _ _ h x y)) z) =
    (product N A).f t (tensorElement _ _ (show p + j = t by omega) x
      ((product N A).f j (tensorElement _ _ e y z))) := by
  let S := (N.functor.obj A).X
  let f := (N.model A).complexIso
  have hs := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (MonObj.mul_assoc (X := S)) t)
    (tensorElement (S ⊗ S) S w (tensorElement S S h (f.inv.f _ x) (f.inv.f _ y)) (f.inv.f _ z))
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_assoc h e w,
    ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, tensorMap_apply,
    HomologicalComplex.id_f, ModuleCat.id_apply] at hs
  simp only [product, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply]
  erw [(isoApp f i).hom_inv_id_apply, (isoApp f j).hom_inv_id_apply]
  exact congrArg (f.hom.f t) hs

/-- For cochain pairings and cochain maps on the inputs and output forming a commuting square,
the square commutes on every pure tensor of bidegree `(p,q)` in degree `t = p+q`. -/
theorem square_apply {A B C D E F : Cochains k} {α : A ⊗ B ⟶ C} {β : D ⊗ E ⟶ F}
    {f : A ⟶ D} {g : B ⟶ E} {l : C ⟶ F} (h : α ≫ l = (f ⊗ₘ g) ≫ β)
    {p q t : ℤ} (e : p + q = t) (x : A.X p) (y : B.X q) :
    l.f t (α.f t (tensorElement _ _ e x y)) = β.f t (tensorElement _ _ e (f.f p x) (g.f q y)) := by
  have hh := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h t)
    (tensorElement _ _ e x y)
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, tensorMap_apply] using hh

/-- For a shuffle functor and a natural bilinear simplicial pairing, the right scalar shuffle
on the first input balances the left scalar shuffle on the second. The two values agree on
every homogeneous triple with `p+q = i`, `q+r = j` and `i+r = t`. -/
theorem shuffle_balance {p q r i j t : ℤ} (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : (normalizeModule U.val).X p) (a : (normalizeModule (Family.regular R).val).X q)
    (y : (normalizeModule V.val).X r) :
    (b.shuffle N).f t (tensorElement _ _ w
      ((U.left.transpose.shuffle N).f i (tensorElement _ _ h x a)) y) =
    (b.shuffle N).f t (tensorElement _ _ (show p + j = t by omega) x
      ((V.left.shuffle N).f j (tensorElement _ _ e a y))) := by
  apply b.inject_output
  have hm := b.shuffle_product N _ _ _ b.presentation.mul
  have hl := U.left.transpose.shuffle_product N b.presentation.i b.presentation.s
    b.presentation.i b.presentation.mul_s
  have hr := V.left.shuffle_product N b.presentation.s b.presentation.j
    b.presentation.j b.presentation.s_mul
  rw [square_apply hm, square_apply hm, square_apply hl, square_apply hr]
  exact product_assoc N b.presentation.A h e w _ _ _

/-- For a shuffle functor and a natural bilinear simplicial pairing, right multiplication
on the second input passes to the output on every homogeneous triple with `p+q = i`,
`q+r = j` and `i+r = t`. -/
theorem shuffle_right {p q r i j t : ℤ} (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : (normalizeModule U.val).X p) (y : (normalizeModule V.val).X q)
    (a : (normalizeModule (Family.regular R).val).X r) :
    (W.left.transpose.shuffle N).f t (tensorElement _ _ w
      ((b.shuffle N).f i (tensorElement _ _ h x y)) a) =
    (b.shuffle N).f t (tensorElement _ _ (show p + j = t by omega) x
      ((V.left.transpose.shuffle N).f j (tensorElement _ _ e y a))) := by
  apply b.inject_output
  have hm := b.shuffle_product N _ _ _ b.presentation.mul
  have ho := W.left.transpose.shuffle_product N b.presentation.l b.presentation.s
    b.presentation.l b.presentation.out_mul_s
  have hr := V.left.transpose.shuffle_product N b.presentation.j b.presentation.s
    b.presentation.j (fun n y a => (mul_comm _ _).trans (b.presentation.s_mul n a y))
  rw [square_apply ho, square_apply hm, square_apply hm, square_apply hr]
  exact product_assoc N b.presentation.A h e w _ _ _

end Pairing
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
