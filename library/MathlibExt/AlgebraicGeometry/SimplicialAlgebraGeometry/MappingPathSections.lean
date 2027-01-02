/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.ParametrizedHomotopy
public import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexFirstContraction

/-!
# Simplices of a mapping path algebra

For a map `f : A ⟶ B`, an `n`-simplex of its mapping path algebra consists of an
`n`-simplex of `A` and a path family in `B` whose initial value is the image of that
simplex under `f`. Restriction along simplex operators is an algebra homomorphism.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

/-- The first-vertex contraction on ordinal maps representing simplices. -/
def cut {m n : SimplexCategory} (q : m ⟶ n) (t : m ⟶ ⦋1⦌) : m ⟶ n :=
  SSet.stdSimplex.objEquiv ((SSet.stdSimplex.homotopyConstFirstId.{0} n.len).h.app (op m)
    (SSet.stdSimplex.objEquiv.symm q, SSet.stdSimplex.objEquiv.symm t))

private lemma cut_apply {m n : SimplexCategory} (q : m ⟶ n) (t : m ⟶ ⦋1⦌) (i : Fin (m.len + 1)) :
    cut q t i = if t i = 0 then 0 else q i :=
  SSet.stdSimplex.homotopyConstFirstId_coordinate.{0} n.len (op m)
    (SSet.stdSimplex.objEquiv.symm q) (SSet.stdSimplex.objEquiv.symm t) i

/-- At time one the contraction returns the original simplex. -/
lemma cut_one {m n : SimplexCategory} (q : m ⟶ n) :
    cut q (SimplexCategory.const m ⦋1⦌ 1) = q := by
  ext i : 3
  exact (cut_apply q _ i).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

/-- The first vertex is fixed throughout the contraction. -/
lemma cut_first {m n : SimplexCategory} (t : m ⟶ ⦋1⦌) :
    cut (SimplexCategory.const m n 0) t = SimplexCategory.const m n 0 := by
  ext i : 3
  exact (cut_apply _ t i).trans (ite_self ..)

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

/-- Values of a family on all restrictions of a simplex and all interval parameters. -/
abbrev Family (n : SimplexCategoryᵒᵖ) := ∀ (m : SimplexCategoryᵒᵖ), (n ⟶ m) → Time m → B.obj m
/-- A source simplex paired with target path values. -/
abbrev Pair (n : SimplexCategoryᵒᵖ) := A.obj n × Family (B := B) n

/-- The subalgebra of natural path families whose initial value is the source image. -/
def sections (n : SimplexCategoryᵒᵖ) : Subalgebra k (Pair (A := A) (B := B) n) where
  carrier := {z | (∀ m l (g : n ⟶ m) (h : m ⟶ l) (t : Time m),
    (B.map h).hom (z.2 m g t) = z.2 l (g ≫ h) (h.unop ≫ t)) ∧
    ∀ m (g : n ⟶ m), z.2 m g (endpoint m 0) = (B.map g).hom ((f.app n).hom z.1)}
  mul_mem' := by
    rintro a b ⟨ha, h₀a⟩ ⟨hb, h₀b⟩
    constructor
    · intro m l g h t
      exact (map_mul (B.map h).hom ..).trans (congrArg₂ (· * ·) (ha ..) (hb ..))
    · intro m g
      change _ * _ = (B.map g).hom ((f.app n).hom (_ * _))
      rw [map_mul, map_mul, h₀a, h₀b]
  add_mem' := by
    rintro a b ⟨ha, h₀a⟩ ⟨hb, h₀b⟩
    constructor
    · intro m l g h t
      exact (map_add (B.map h).hom ..).trans (congrArg₂ (· + ·) (ha ..) (hb ..))
    · intro m g
      change _ + _ = (B.map g).hom ((f.app n).hom (_ + _))
      rw [map_add, map_add, h₀a, h₀b]
  algebraMap_mem' r := by
    constructor
    · intro m l g h t
      exact (B.map h).hom.commutes r
    · intro m g
      exact ((B.map g).hom.commutes r).symm.trans
        (congrArg (B.map g).hom ((f.app n).hom.commutes r).symm)

/-- The source coordinate of a path family. -/
abbrev src {n : SimplexCategoryᵒᵖ} : sections f n →ₐ[k] A.obj n :=
  (AlgHom.fst k _ _).comp (sections f n).val

/-- Evaluate a target path family at a restricted simplex and a time. -/
abbrev sample {n : SimplexCategoryᵒᵖ} (m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (t : Time m) :
    sections f n →ₐ[k] B.obj m :=
  (Pi.evalAlgHom k _ t).comp <| (Pi.evalAlgHom k _ g).comp <| (Pi.evalAlgHom k _ m).comp <|
    (AlgHom.snd k (A.obj n) (Family (B := B) n)).comp (sections f n).val

/-- Restriction of a path family along a simplex operator. -/
def restrict {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : sections f n →ₐ[k] sections f m := by
  refine (((A.map θ).hom.comp (src f)).prod (AlgHom.pi fun l => AlgHom.pi fun g =>
    AlgHom.pi fun t => sample f l (θ ≫ g) t)).codRestrict _ ?_
  intro z
  constructor
  · intro l d g h t
    change (B.map h).hom (z.1.2 l (θ ≫ g) t) = z.1.2 d (θ ≫ g ≫ h) _
    rw [← Category.assoc]
    exact z.2.1 ..
  · intro l g
    change z.1.2 l (θ ≫ g) _ = (B.map g).hom ((f.app m).hom ((A.map θ).hom z.1.1))
    rw [z.2.2, B.map_comp]
    exact congrArg (B.map g).hom (ConcreteCategory.congr_hom (f.naturality θ) z.1.1).symm

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
