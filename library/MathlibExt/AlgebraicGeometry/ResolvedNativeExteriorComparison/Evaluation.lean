/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Evaluation of cofibrant simplicial algebras

Over a commutative ring `k`, coinducing a surjective commutative `k`-algebra map at a fixed
simplex gives an underlying map of simplicial sets that lifts against every monomorphism.
If every such coinduced map is a weak equivalence on realization, then in that simplex
degree the Kähler differentials of any cofibrant simplicial commutative `k`-algebra are flat.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

universe u

variable {k : Type u} [CommRing k] (n : SimplexCategory)

/-- Coinduction of a commutative `k`-algebra at `n`, with one coordinate at `m` for
each simplex map from `n` to `m`. -/
def coinduced (B : CommAlgCat.{u} k) : SAlg k where
  obj m := CommAlgCat.of k ((n ⟶ m.unop) → B)
  map {i j} f := CommAlgCat.ofHom (AlgHom.pi fun v : n ⟶ j.unop =>
    Pi.evalAlgHom k (fun _ : n ⟶ i.unop => B) (v ≫ f.unop))
  map_id i := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    funext v
    change x (v ≫ (𝟙 i).unop) = x v
    simp
  map_comp {i j m} f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    funext v
    change x (v ≫ (f ≫ g).unop) = x ((v ≫ g.unop) ≫ f.unop)
    simp

variable {B C : CommAlgCat.{u} k}

/-- The coordinatewise map of simplicial algebras coinduced at `n` by `p`. -/
def coinducedMap (p : B ⟶ C) : coinduced n B ⟶ coinduced n C where
  app m := CommAlgCat.ofHom (AlgHom.pi fun g : n ⟶ m.unop =>
    p.hom.comp (Pi.evalAlgHom k (fun _ : n ⟶ m.unop => B) g))
  naturality _ _ _ := rfl

private def extendAlgebra {X : SAlg k} (f : X.obj (op n) →ₐ[k] B) :
    X ⟶ coinduced n B where
  app m := CommAlgCat.ofHom (AlgHom.pi fun g : n ⟶ m.unop => f.comp (X.map g.op).hom)
  naturality i j v := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    funext g
    change f (X.map g.op (X.map v x)) = f (X.map (g ≫ v.unop).op x)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
    rfl

private def extendFunction {X : SSet.{u}} (f : X.obj (op n) → B) :
    X ⟶ (underlying k).obj (coinduced n B) where
  app m := TypeCat.ofHom fun x (g : n ⟶ m.unop) => f (X.map g.op x)
  naturality i j v := by
    apply ConcreteCategory.hom_ext
    intro x
    funext g
    change f (X.map g.op (X.map v x)) = f (X.map (g ≫ v.unop).op x)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp]
    rfl

private lemma evaluate {X : SSet.{u}} (f : X ⟶ (underlying k).obj (coinduced n B))
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) (g : n ⟶ m.unop) :
    f.app (op n) (X.map g.op x) (𝟙 n) = f.app m x g := by
  have h := congrArg (fun w : (n ⟶ n) → B => w (𝟙 n))
    (ConcreteCategory.congr_hom (f.naturality g.op) x)
  change f.app (op n) (X.map g.op x) (𝟙 n) = f.app m x (𝟙 n ≫ g) at h
  simpa using h

/-- A surjective commutative algebra map coinduced at `n` has the right lifting property
against every monomorphism of simplicial sets after forgetting the algebra structure. -/
theorem coinducedMap_lifts (p : B ⟶ C) (hp : Function.Surjective p.hom)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    HasLiftingProperty i ((underlying k).map (coinducedMap n p)) where
  sq_hasLift {f g} sq := by
    classical
    have inj : Function.Injective (i.app (op n)) := (mono_iff_injective _).mp inferInstance
    let h : Y.obj (op n) → B := fun y =>
      if e : ∃ x, i.app (op n) x = y then f.app (op n) e.choose (𝟙 n)
      else (hp (g.app (op n) y (𝟙 n))).choose
    have left (x : X.obj (op n)) : h (i.app (op n) x) = f.app (op n) x (𝟙 n) := by
      have e : ∃ z, i.app (op n) z = i.app (op n) x := ⟨x, rfl⟩
      dsimp [h]
      rw [dite_eq_left e, inj e.choose_spec]
    have right (y : Y.obj (op n)) : p (h y) = g.app (op n) y (𝟙 n) := by
      by_cases e : ∃ x, i.app (op n) x = y
      · obtain ⟨x, rfl⟩ := e
        rw [left]
        exact congrArg (fun w : (n ⟶ n) → C => w (𝟙 n))
          (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op n)) x)
      · dsimp [h]
        rw [dite_eq_right e]
        exact (hp _).choose_spec
    refine CommSq.HasLift.mk' { l := extendFunction n (B := B) h, fac_left := ?_, fac_right := ?_ }
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      funext z
      change h (Y.map z.op (i.app m x)) = f.app m x z
      rw [← show i.app (op n) (X.map z.op x) = Y.map z.op (i.app m x) from
        ConcreteCategory.congr_hom (i.naturality z.op) x, left, evaluate]
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      funext z
      change p (h (Y.map z.op x)) = g.app m x z
      rw [right, evaluate]

/-- If coinducing every surjective commutative `k`-algebra map at `n` gives a weak
equivalence on realization, the degree-`n` Kähler differentials of any cofibrant
simplicial `k`-algebra are flat over its degree-`n` term. -/
theorem flat_of_coinducedMap_weak {X : SAlg k} (hX : IsAlgebraCofibrant X)
    (hw : ∀ {B C : CommAlgCat.{u} k} (p : B ⟶ C), Function.Surjective p.hom →
      AlgebraWeakEquivalence (coinducedMap n p)) :
    Module.Flat (X.obj (op n)) Ω[X.obj (op n)⁄k] := by
  have hfib {B C : CommAlgCat.{u} k} (p : B ⟶ C) (hp : Function.Surjective p.hom) :
      IsAlgebraTrivialFibration (coinducedMap n p) := by
    refine ⟨?_, hw p hp⟩
    intro X Y i hi
    have : Mono i := SSet.modelCategoryQuillen.J_le_monomorphisms i hi
    exact coinducedMap_lifts n p hp i
  have : Algebra.FormallySmooth k (X.obj (op n)) := by
    apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro A _ _ I _ f
    let p : CommAlgCat.of k A ⟶ CommAlgCat.of k (A ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
    obtain ⟨l, hl⟩ := hX _ _ _ (hfib p (Ideal.Quotient.mkₐ_surjective k I))
      (extendAlgebra n (B := CommAlgCat.of k (A ⧸ I)) f)
    refine ⟨(Pi.evalAlgHom k (fun _ : n ⟶ n => A) (𝟙 n)).comp (l.app (op n)).hom, ?_⟩
    ext x
    have w := congrArg (fun z : (n ⟶ n) → A ⧸ I => z (𝟙 n))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op n)) x)
    change Ideal.Quotient.mkₐ k I (l.app (op n) x (𝟙 n)) = f (X.map (𝟙 n).op x) at w
    rw [op_id, X.map_id] at w
    exact w
  infer_instance

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
