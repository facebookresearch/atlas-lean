/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Category.Pointed.Smash.Basic

/-!
# The smash product of pointed simplicial sets

The theorem `MathlibExt.Topology.SimplicialSmashProductWanted.exists_smash_product`
constructs the degreewise smash quotient, its induced simplicial maps, and its
compatible basepoint from compatible basepoint families in two simplicial sets.

## Main results

* `MathlibExt.Topology.SimplicialSmashProductWanted.exists_smash_product`.

## References

M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, Journal of the
American Mathematical Society 13 (2000), §§1.1 and 2.1,
DOI: 10.1090/S0894-0347-99-00320-3.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace MathlibExt.Topology.SimplicialSmashProductWanted

/-- The smash product of pointed simplicial sets is the quotient of their product by
`(X × {∗}) ∪ ({∗} × Y)`. The chosen basepoints form compatible families of simplices.
In every simplicial degree, the quotient map is surjective and identifies two pairs
exactly when they are equal or both have a basepoint coordinate. All simplicial
structure maps, including faces and degeneracies, are induced from the product.
The collapsed subset supplies a basepoint preserved by these maps.

Source: M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, Journal of the
American Mathematical Society 13 (2000), §§1.1 and 2.1,
DOI: 10.1090/S0894-0347-99-00320-3. -/
public theorem exists_smash_product (X : SSet.{u}) (Y : SSet.{v})
    (x₀ : ∀ n : SimplexCategoryᵒᵖ, X.obj n)
    (y₀ : ∀ n : SimplexCategoryᵒᵖ, Y.obj n)
    (hx₀ : ∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), X.map f (x₀ n) = x₀ m)
    (hy₀ : ∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), Y.map f (y₀ n) = y₀ m) :
    ∃ (Z : SSet.{max u v}) (z₀ : ∀ n : SimplexCategoryᵒᵖ, Z.obj n)
      (q : ∀ n : SimplexCategoryᵒᵖ, X.obj n × Y.obj n → Z.obj n),
      (∀ n : SimplexCategoryᵒᵖ, Function.Surjective (q n)) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (a b : X.obj n × Y.obj n),
        q n a = q n b ↔ a = b ∨
          ((a.1 = x₀ n ∨ a.2 = y₀ n) ∧ (b.1 = x₀ n ∨ b.2 = y₀ n))) ∧
      (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (a : X.obj n × Y.obj n),
        Z.map f (q n a) = q m (X.map f a.1, Y.map f a.2)) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (a : X.obj n × Y.obj n),
        q n a = z₀ n ↔ a.1 = x₀ n ∨ a.2 = y₀ n) ∧
      (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), Z.map f (z₀ n) = z₀ m) := by
  let A (n : SimplexCategoryᵒᵖ) : Pointed.{max u v} := Pointed.of (ULift.up.{v} (x₀ n))
  let B (n : SimplexCategoryᵒᵖ) : Pointed.{max u v} := Pointed.of (ULift.up.{u} (y₀ n))
  let F {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : A n ⟶ A m :=
    ⟨fun a => ULift.up (X.map f a.down), congrArg ULift.up (hx₀ n m f)⟩
  let G {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : B n ⟶ B m :=
    ⟨fun b => ULift.up (Y.map f b.down), congrArg ULift.up (hy₀ n m f)⟩
  let Z : SSet.{max u v} :=
    { obj := fun n => Pointed.smash (A n) (B n)
      map := fun f => ↾(Pointed.smash.map (F f) (G f)).toFun
      map_id := by
        intro n
        ext z
        induction z using Pointed.smash.ind with
        | h a b => cases a; cases b; simp [F, G]
      map_comp := by
        intro n m k f g
        ext z
        induction z using Pointed.smash.ind with
        | h a b => simp [F, G, Functor.map_comp] }
  let q (n : SimplexCategoryᵒᵖ) (a : X.obj n × Y.obj n) : Z.obj n :=
    Pointed.smash.mk (X := A n) (Y := B n) (ULift.up a.1) (ULift.up a.2)
  refine ⟨Z, fun n => (Pointed.smash (A n) (B n)).point, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro n z
    obtain ⟨⟨a, b⟩, h⟩ := Pointed.smash.mk_surjective (X := A n) (Y := B n) z
    exact ⟨(a.down, b.down), h⟩
  · intro n a b
    simpa only [q, ULift.up_inj, A, B, ← Prod.ext_iff] using
      (Pointed.smash.mk_eq_mk_iff (X := A n) (Y := B n)
        (x := ULift.up a.1) (y := ULift.up a.2)
        (x' := ULift.up b.1) (y' := ULift.up b.2))
  · intro n m f a
    exact Pointed.smash.map_mk (F f) (G f) (ULift.up a.1) (ULift.up a.2)
  · intro n a
    simpa only [q, A, B, ULift.up_inj] using
      (Pointed.smash.mk_eq_point_iff (X := A n) (Y := B n)
        (x := ULift.up a.1) (y := ULift.up a.2))
  · intro n m f
    exact (Pointed.smash.map (F f) (G f)).map_point

end MathlibExt.Topology.SimplicialSmashProductWanted
