/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Tensor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A free simplicial cover

Over a simplicial commutative algebra, extend a family of generators commuting with
simplicial restrictions by linear combinations. Taking one representable for each
element of each term of a simplicial module gives a levelwise surjection onto it.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Family

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R}
    {n m : SimplexCategoryᵒᵖ} {A B : SSet.{u}}

private def push (R : SAlg k) (A : SSet.{u}) (f : n ⟶ m) :
    (A.obj n →₀ R.obj n) →ₗ[k] (A.obj m →₀ R.obj m) :=
  Finsupp.lsum k fun x => (Finsupp.lsingle (A.map f x)).comp (R.map f).hom.toLinearMap

private theorem push_single (f : n ⟶ m) (x : A.obj n) (a : R.obj n) :
    push R A f (Finsupp.single x a) = Finsupp.single (A.map f x) (R.map f a) :=
  Finsupp.lsum_single k _ _ _

/-- The simplicial module freely generated over `R` by a simplicial set. -/
@[no_expose] def free (R : SAlg k) (A : SSet.{u}) : Family R where
  val :=
    { obj := fun n => ModuleCat.of k (A.obj n →₀ R.obj n)
      map := fun f => ModuleCat.ofHom (push R A f)
      map_id := by
        intro n
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change push R A (𝟙 n) x = x
        induction x using Finsupp.induction_linear with
        | zero => exact map_zero _
        | add x y hx hy => rw [map_add, hx, hy]
        | single x a => rw [push_single, A.map_id, R.map_id]; rfl
      map_comp := by
        intro n m l f g
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change push R A (f ≫ g) x = push R A g (push R A f x)
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
        | single x a => rw [push_single, push_single, push_single, A.map_comp, R.map_comp]; rfl }
  mod n := by infer_instance
  tower n := by infer_instance
  map_smul {n m} f a x := by
    change push R A f (a • x) = R.map f a • push R A f x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | single x b =>
      rw [Finsupp.smul_single, push_single, push_single, Finsupp.smul_single]
      exact congrArg (Finsupp.single _) (map_mul (R.map f).hom a b)

/-- One generator of the free module with a specified coefficient. -/
@[no_expose] def basis (x : A.obj n) : R.obj n →ₗ[R.obj n] (free R A).val.obj n :=
  Finsupp.lsingle x

/-- Restriction transports the generator and its coefficient. -/
theorem map_basis (f : n ⟶ m) (x : A.obj n) (a : R.obj n) :
    (free R A).val.map f (basis x a) = basis (A.map f x) (R.map f a) :=
  push_single f x a

/-- In any degree of a free module over a simplicial commutative algebra, a property holds for
every element if it holds at zero and on each generator with arbitrary coefficient and is
preserved by addition, by `Finsupp.induction_linear`. -/
@[elab_as_elim] theorem free_induction {C : (free R A).val.obj n → Prop} (v : (free R A).val.obj n)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (single : ∀ x (a : R.obj n), C (basis x a)) : C v :=
  Finsupp.induction_linear (ι := A.obj n) (M := R.obj n) (motive := C) v zero add single

/-- For a family of elements of a simplicial module indexed by a simplicial set and compatible
with all restrictions, extend linearly from the free module using `Finsupp.linearCombination`. -/
@[no_expose] def extend (v : ∀ n, A.obj n → U.val.obj n)
    (h : ∀ n m (f : n ⟶ m) (x : A.obj n), U.val.map f (v n x) = v m (A.map f x)) :
    (free R A).Hom U where
  val :=
    { app := fun n => ModuleCat.ofHom
          ((Finsupp.linearCombination (R.obj n) (v n)).restrictScalars k)
      naturality := by
        intro n m f
        ext z
        induction z using free_induction with
        | zero => rw [map_zero, map_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single x a =>
          rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_basis]
          change Finsupp.linearCombination (R.obj m) (v m)
            (Finsupp.single (A.map f x) (R.map f a)) =
              U.val.map f (Finsupp.linearCombination (R.obj n) (v n) (Finsupp.single x a))
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, U.map_smul, h] }
  linear n a x := _root_.map_smul (Finsupp.linearCombination (R.obj n) (v n)) a
    (show A.obj n →₀ R.obj n from x)

/-- For a family of elements compatible with all simplicial restrictions, the linear extension
sends each generator with coefficient `a` to `a` times the specified value. -/
theorem extend_basis (v : ∀ n, A.obj n → U.val.obj n)
    (h : ∀ n m (f : n ⟶ m) (x : A.obj n), U.val.map f (v n x) = v m (A.map f x))
    (x : A.obj n) (a : R.obj n) :
    (extend v h).val.app n (basis x a) = a • v n x :=
  Finsupp.linearCombination_single _ _ _

/-- The linear map of free modules induced by a map of simplicial sets. -/
def freeMap (R : SAlg k) (f : A ⟶ B) : (free R A).Hom (free R B) :=
  extend (fun n x => basis (R := R) (f.app n x) 1) (by
    intro n m g x
    rw [map_basis, show R.map g 1 = 1 from map_one (R.map g).hom]
    exact congrArg (fun y => basis (R := R) y 1)
      (ConcreteCategory.congr_hom (f.naturality g).symm x))

/-- The induced free map leaves the coefficient unchanged. -/
theorem freeMap_basis (f : A ⟶ B) (x : A.obj n) (a : R.obj n) :
    (freeMap R f).val.app n (basis x a) = basis (f.app n x) a := by
  rw [freeMap, extend_basis]
  rw [← _root_.map_smul, smul_eq_mul, mul_one]

/-- The disjoint union of the standard simplices of a family of dimensions. -/
def simplices {I : Type u} (d : I → ℕ) : SSet.{u} where
  obj n := Σ i : I, (Δ[d i] : SSet.{u}).obj n
  map f := ↾fun x => ⟨x.1, (Δ[d x.1] : SSet.{u}).map f x.2⟩
  map_id n := by
    apply ConcreteCategory.hom_ext; intro x
    change (⟨x.1, (Δ[d x.1] : SSet.{u}).map (𝟙 n) x.2⟩ : Σ i : I, (Δ[d i]).obj n) = x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {n m l} f g := by
    apply ConcreteCategory.hom_ext; intro x
    change (⟨x.1, (Δ[d x.1] : SSet.{u}).map (f ≫ g) x.2⟩ :
      Σ i : I, (Δ[d i]).obj l) = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- One label for each element of each simplicial term. -/
abbrev Labels (U : Family R) := Σ n : SimplexCategoryᵒᵖ, U.val.obj n

/-- Dimension of the simplex representing a labeled element. -/
def dimension (U : Family R) (x : U.Labels) := x.1.unop.len

private def represent (U : Family R) (n : SimplexCategoryᵒᵖ)
    (z : (simplices U.dimension).obj n) : U.val.obj n :=
  U.val.map (SSet.stdSimplex.objEquiv z.2).op z.1.2

/-- The canonical free cover evaluates a simplex by pulling back its label. -/
@[no_expose] def cover (U : Family R) :
    (free R (simplices U.dimension)).Hom U :=
  extend (represent U) (by
    intro n m f x
    unfold represent
    rw [← ModuleCat.comp_apply, ← U.val.map_comp]
    rfl)

/-- For a simplicial module over a simplicial commutative algebra, the canonical free cover is
surjective in every degree. The identity simplex of each label gives a preimage. -/
theorem cover_surjective (U : Family R) (n) : Function.Surjective (U.cover.val.app n) := by
  intro x
  let z : (simplices U.dimension).obj n :=
    ⟨⟨n, x⟩, SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)⟩
  refine ⟨basis z 1, ?_⟩
  rw [cover, extend_basis, one_smul]
  change U.val.map (𝟙 n) x = x
  rw [U.val.map_id]
  rfl

variable {C : SSet.{u}} (R : SAlg k) (op : ∀ n, A.obj n → B.obj n → C.obj n)

private def bilinear (n) : (free R A).val.obj n →ₗ[R.obj n]
    (free R B).val.obj n →ₗ[R.obj n] (free R C).val.obj n :=
  Finsupp.linearCombination (R.obj n) fun x =>
    Finsupp.linearCombination (R.obj n) fun y => basis (op n x y) 1

private theorem bilinear_basis (x : A.obj n) (y : B.obj n) (a b : R.obj n) :
    bilinear R op n (basis x a) (basis y b) = basis (op n x y) (a*b) := by
  unfold bilinear
  change (Finsupp.linearCombination (R.obj n) (fun x =>
    Finsupp.linearCombination (R.obj n) (fun y => basis (op n x y) 1))
      (Finsupp.single x a)) (Finsupp.single y b) = _
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
    ← _root_.map_smul, ← _root_.map_smul, smul_eq_mul, smul_eq_mul, mul_one]

variable (h : ∀ n m (f : n ⟶ m) x y, C.map f (op n x y) = op m (A.map f x) (B.map f y))

/-- Extend a simplicial operation on two sets of generators by bilinearity,
using `Finsupp.linearCombination` in each argument. -/
@[no_expose] def freePair (h : ∀ n m (f : n ⟶ m) x y,
    C.map f (op n x y) = op m (A.map f x) (B.map f y)) :
    Pairing (free R A) (free R B) (free R C) where
  app := bilinear R op
  natural {n m} f x y := by
    induction x using free_induction with
    | zero => simp
    | add x z hx hz => rw [map_add, LinearMap.add_apply, map_add, map_add, map_add,
        LinearMap.add_apply, hx, hz]
    | single x a =>
      induction y using free_induction with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      | single y b =>
        rw [bilinear_basis, map_basis, map_basis, map_basis, bilinear_basis,
          h, show R.map f (a*b) = R.map f a * R.map f b from map_mul (R.map f).hom _ _]

/-- For a binary operation on simplicial sets commuting with every restriction, the
bilinear extension on two generators applies the operation to their labels and multiplies
their coefficients. -/
theorem freePair_basis (x : A.obj n) (y : B.obj n) (a b : R.obj n) :
    (freePair R op h).app n (basis x a) (basis y b) = basis (op n x y) (a*b) :=
  bilinear_basis R op x y a b

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Family
