/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Moore

/-!
# Realizing a simplicial pairing by multiplication

For a natural levelwise bilinear pairing over a simplicial commutative algebra, place
the two inputs and output in separate summands alongside the scalars. Multiplication
in this simplicial commutative algebra realizes the pairing on the two input summands.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

universe u
variable {k : Type u} [CommRing k] {R : SAlg k}

/-- For a simplicial commutative algebra `R` over a commutative ring `k`, a simplicial
`k`-module with levelwise `R`-actions extending the `k`-action through scalar towers and
restriction maps semilinear over those of `R`. -/
structure Family (R : SAlg k) where
  val : SimplicialObject (ModuleCat.{u} k)
  [mod : ∀ n, Module (R.obj n) (val.obj n)]
  [tower : ∀ n, IsScalarTower k (R.obj n) (val.obj n)]
  map_smul : ∀ {n m} (f : n ⟶ m) (a : R.obj n) (x : val.obj n),
    val.map f (a • x) = R.map f a • val.map f x

attribute [instance] Family.mod Family.tower

/-- For three simplicial module families over a simplicial commutative algebra `R`, a levelwise
`R`-bilinear pairing commuting with every simplicial map. -/
structure Pairing (U V W : Family R) where
  app : ∀ n, U.val.obj n →ₗ[R.obj n] V.val.obj n →ₗ[R.obj n] W.val.obj n
  natural : ∀ {n m} (f : n ⟶ m) (x : U.val.obj n) (y : V.val.obj n),
    W.val.map f (app n x y) = app m (U.val.map f x) (V.val.map f y)

namespace Pairing

variable {U V W : Family R} (b : Pairing U V W)

/-- The four coordinates of the algebra realizing the pairing `b`. -/
private def Split (_ : Pairing U V W) (n : SimplexCategoryᵒᵖ) :=
  R.obj n × U.val.obj n × V.val.obj n × W.val.obj n

namespace Split

variable {n m : SimplexCategoryᵒᵖ}

private instance : AddCommGroup (b.Split n) := by unfold Split; infer_instance
private instance : Module k (b.Split n) := by unfold Split; infer_instance

private def product (x y : b.Split n) : b.Split n :=
  (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1,
    x.1 • y.2.2.1 + y.1 • x.2.2.1,
    x.1 • y.2.2.2 + y.1 • x.2.2.2 + b.app n x.2.1 y.2.2.1 + b.app n y.2.1 x.2.2.1)

private theorem comm (x y : b.Split n) : product b x y = product b y x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [product, mul_comm x.1] <;> abel

private theorem assoc (x y z : b.Split n) :
    product b (product b x y) z = product b x (product b y z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [product, mul_assoc, smul_add, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, ← mul_smul, mul_comm z.1] <;> abel

private theorem distrib (x y z : b.Split n) :
    product b x (y + z) = product b x y + product b x z := by
  rcases y with ⟨a, u, v, w⟩
  rcases z with ⟨c, t, r, s⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [product, Split, Prod.fst_add, Prod.snd_add, mul_add, smul_add, add_smul, map_add,
      LinearMap.add_apply] <;> abel

private theorem unit (x : b.Split n) : product b (1, 0, 0, 0) x = x := by
  simp [product]

private theorem zero (x : b.Split n) : product b (0, 0, 0, 0) x = (0, 0, 0, 0) := by
  simp [product]

private instance : CommRing (b.Split n) where
  mul := product b
  one := (1, 0, 0, 0)
  mul_comm := comm b
  mul_assoc := assoc b
  left_distrib := distrib b
  right_distrib x y z := by
    change product b (x + y) z = product b x z + product b y z
    rw [comm, distrib, comm b z x, comm b z y]
  one_mul := unit b
  mul_one x := (comm b x _).trans (unit b x)
  zero_mul := zero b
  mul_zero x := (comm b x _).trans (zero b x)

private instance : Algebra k (b.Split n) where
  algebraMap :=
    { toFun := fun c => (algebraMap k (R.obj n) c, 0, 0, 0)
      map_one' := by simp only [map_one]; rfl
      map_zero' := by simp only [map_zero]; rfl
      map_add' := by
        intro a c
        simp only [map_add, Split, Prod.mk_add_mk, zero_add]
      map_mul' := by
        intro a c
        change _ = product b _ _
        simp [product] }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    change c • x = product b (algebraMap k (R.obj n) c, 0, 0, 0) x
    rcases x with ⟨a, u, v, w⟩
    simp [product, Split, Prod.smul_mk, algebraMap_smul, Algebra.smul_def c a]

private def restrict (f : n ⟶ m) : b.Split n →ₐ[k] b.Split m where
  toFun x := (R.map f x.1, U.val.map f x.2.1, V.val.map f x.2.2.1, W.val.map f x.2.2.2)
  map_one' := by
    change (R.map f 1, U.val.map f 0, V.val.map f 0, W.val.map f 0) = (1, 0, 0, 0)
    simp
  map_zero' := by
    change (R.map f 0, U.val.map f 0, V.val.map f 0, W.val.map f 0) = (0, 0, 0, 0)
    simp
  map_add' x y := by simp [Split, Prod.mk_add_mk]
  map_mul' x y := by
    change (R.map f (product b x y).1, U.val.map f (product b x y).2.1,
      V.val.map f (product b x y).2.2.1, W.val.map f (product b x y).2.2.2) =
        product b _ _
    simp [product, Family.map_smul, natural]
  commutes' c := by
    change (R.map f (algebraMap k (R.obj n) c), U.val.map f 0, V.val.map f 0, W.val.map f 0) =
      (algebraMap k (R.obj m) c, 0, 0, 0)
    rw [show R.map f (algebraMap k (R.obj n) c) = _ from (R.map f).hom.commutes c]
    simp

end Split

private def algebra : SAlg k where
  obj n := CommAlgCat.of k (b.Split n)
  map f := CommAlgCat.ofHom (Split.restrict b f)
  map_id n := by
    ext x
    change (R.map (𝟙 n) x.1, U.val.map (𝟙 n) x.2.1, V.val.map (𝟙 n) x.2.2.1,
      W.val.map (𝟙 n) x.2.2.2) = x
    simp
  map_comp {n m l} f g := by
    ext x
    change (R.map (f ≫ g) x.1, U.val.map (f ≫ g) x.2.1,
      V.val.map (f ≫ g) x.2.2.1, W.val.map (f ≫ g) x.2.2.2) = _
    rw [R.map_comp, U.val.map_comp, V.val.map_comp, W.val.map_comp]
    rfl

private def left : U.val ⟶ b.algebra ⋙ toModules k where
  app n := ModuleCat.ofHom (show U.val.obj n →ₗ[k] b.Split n from
    { toFun := fun x => (0, x, 0, 0)
      map_add' := by intros; simp [Split, Prod.mk_add_mk]
      map_smul' := by intros; simp [Split, Prod.smul_mk] })
  naturality {n m} f := by
    ext x
    change (0, U.val.map f x, 0, 0) =
      (R.map f 0, U.val.map f x, V.val.map f 0, W.val.map f 0)
    simp

private def right : V.val ⟶ b.algebra ⋙ toModules k where
  app n := ModuleCat.ofHom (show V.val.obj n →ₗ[k] b.Split n from
    { toFun := fun x => (0, 0, x, 0)
      map_add' := by intros; simp [Split, Prod.mk_add_mk]
      map_smul' := by intros; simp [Split, Prod.smul_mk] })
  naturality {n m} f := by
    ext x
    change (0, 0, V.val.map f x, 0) =
      (R.map f 0, U.val.map f 0, V.val.map f x, W.val.map f 0)
    simp

private def output : W.val ⟶ b.algebra ⋙ toModules k where
  app n := ModuleCat.ofHom (show W.val.obj n →ₗ[k] b.Split n from
    { toFun := fun x => (0, 0, 0, x)
      map_add' := by intros; simp [Split, Prod.mk_add_mk]
      map_smul' := by intros; simp [Split, Prod.smul_mk] })
  naturality {n m} f := by
    ext x
    change (0, 0, 0, W.val.map f x) =
      (R.map f 0, U.val.map f 0, V.val.map f 0, W.val.map f x)
    simp

private def scalar : R ⋙ toModules k ⟶ b.algebra ⋙ toModules k where
  app n := ModuleCat.ofHom (show R.obj n →ₗ[k] b.Split n from
    { toFun := fun a => (a, 0, 0, 0)
      map_add' := by intros; simp [Split, Prod.mk_add_mk]
      map_smul' := by intros; simp [Split, Prod.smul_mk] })
  naturality {n m} f := by
    ext a
    change (R.map f a, 0, 0, 0) =
      (R.map f a, U.val.map f 0, V.val.map f 0, W.val.map f 0)
    simp

private def readout : b.algebra ⋙ toModules k ⟶ W.val where
  app n := ModuleCat.ofHom (show b.Split n →ₗ[k] W.val.obj n from
    { toFun := fun x => x.2.2.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl })
  naturality _ _ _ := rfl

/-- A realization of the pairing by multiplication in a simplicial algebra. The scalar
map `s` acts on the first input on the right and on the second input on the left.
The output coordinate has a simplicial retraction and carries the right scalar action. -/
structure Presentation where
  A : SAlg k
  i : U.val ⟶ A ⋙ toModules k
  j : V.val ⟶ A ⋙ toModules k
  l : W.val ⟶ A ⋙ toModules k
  s : R ⋙ toModules k ⟶ A ⋙ toModules k
  π : A ⋙ toModules k ⟶ W.val
  retract : ∀ n (x : W.val.obj n), π.app n (l.app n x) = x
  mul : ∀ n (x : U.val.obj n) (y : V.val.obj n),
    (show A.obj n from i.app n x) * (show A.obj n from j.app n y) = l.app n (b.app n x y)
  mul_s : ∀ n (x : U.val.obj n) (a : R.obj n),
    (show A.obj n from i.app n x) * (show A.obj n from s.app n a) = i.app n (a • x)
  s_mul : ∀ n (a : R.obj n) (y : V.val.obj n),
    (show A.obj n from s.app n a) * (show A.obj n from j.app n y) = j.app n (a • y)
  out_mul_s : ∀ n (z : W.val.obj n) (a : R.obj n),
    (show A.obj n from l.app n z) * (show A.obj n from s.app n a) = l.app n (a • z)

/-- Every natural levelwise bilinear pairing has a presentation with four summands. -/
@[no_expose] def presentation : b.Presentation where
  A := b.algebra
  i := b.left
  j := b.right
  l := b.output
  s := b.scalar
  π := b.readout
  retract _ _ := rfl
  mul n x y := by
    change Split.product b (n := n) (0, x, 0, 0) (0, 0, y, 0) = (0, 0, 0, b.app n x y)
    simp [Split.product]
  mul_s n x a := by
    change Split.product b (n := n) (0, x, 0, 0) (a, 0, 0, 0) = (0, a • x, 0, 0)
    simp [Split.product]
  s_mul n a y := by
    change Split.product b (n := n) (a, 0, 0, 0) (0, 0, y, 0) = (0, 0, a • y, 0)
    simp [Split.product]
  out_mul_s n z a := by
    change Split.product b (n := n) (0, 0, 0, z) (a, 0, 0, 0) = (0, 0, 0, a • z)
    simp [Split.product]

end Pairing
end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
