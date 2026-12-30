/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Contraction
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Sums
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexFirstContraction

/-!
# Relative shuffle with a levelwise flat second argument

Fix a shuffle algebra functor and a cofibrant coefficient module identified equivariantly
with the normalization of a levelwise flat simplicial module. The relative shuffle is
then a quasi-isomorphism for every simplicial first factor. Contractions of the standard
simplices to their first vertices transfer the cone primitives from sums of regular
modules to free covers.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R}

namespace Family

variable {I : Type u} (d : I → ℕ)

private def index : simplices d ⟶ discrete I where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

private def origin : discrete I ⟶ simplices d where
  app n := ↾fun i => ⟨i, SSet.stdSimplex.objEquiv.symm (n.unop.const ⦋d i⦌ 0)⟩
  naturality _ _ _ := rfl

private def contract (n) (t : (Δ[1] : SSet.{u}).obj n) (x : (simplices d).obj n) :
    (simplices d).obj n :=
  ⟨x.1, (SSet.stdSimplex.homotopyConstFirstId.{u} (d x.1)).h.app n (x.2, t)⟩

private lemma natural (n m) (f : n ⟶ m) (t : (Δ[1] : SSet.{u}).obj n)
    (x : (simplices d).obj n) :
    (simplices d).map f (contract d n t x) =
      contract d m ((Δ[1] : SSet.{u}).map f t) ((simplices d).map f x) :=
  congrArg (fun z => (⟨x.1, z⟩ : Σ i : I, (Δ[d i] : SSet.{u}).obj m))
    (by
      let h := (SSet.stdSimplex.homotopyConstFirstId.{u} (d x.1)).h
      exact congrArg (fun g : ((Δ[d x.1] : SSet.{u}) ⊗ Δ[1]).obj n ⟶
        (Δ[d x.1] : SSet.{u}).obj m => g (x.2, t)) (h.naturality f).symm)

private lemma start (n) (x : (simplices d).obj n) :
    contract d n (SSet.stdSimplex.const 1 0 n) x = (origin d).app n ((index d).app n x) :=
  congrArg (fun z => (⟨x.1, z⟩ : Σ i : I, (Δ[d i] : SSet.{u}).obj n))
    (by
      apply SSet.stdSimplex.objEquiv.injective
      ext a : 3
      have h := SSet.stdSimplex.homotopyConstFirstId_coordinate
        (d x.1) n x.2 (SSet.stdSimplex.const 1 0 n) a
      rw [show SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const 1 0 n) a = 0 from rfl,
        ite_eq_left rfl] at h
      exact h)

private lemma finish (n) (x : (simplices d).obj n) :
    contract d n (SSet.stdSimplex.const 1 1 n) x = x :=
  congrArg (fun z => (⟨x.1, z⟩ : Σ i : I, (Δ[d i] : SSet.{u}).obj n))
    (by
      apply SSet.stdSimplex.objEquiv.injective
      ext a : 3
      have h := SSet.stdSimplex.homotopyConstFirstId_coordinate
        (d x.1) n x.2 (SSet.stdSimplex.const 1 1 n) a
      rw [show SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const 1 1 n) a = 1 from rfl,
        ite_eq_right (by decide)] at h
      exact h)

private def retract (R : SAlg k) :
    Interval.Contraction (freeMap R (index d)) (freeMap R (origin d)) where
  act := freePair R (contract d) (natural d)
  start n x := by
    induction x using free_induction with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single x a => rw [freePair_basis, one_mul, start, freeMap_basis, freeMap_basis]
  finish n x := by
    induction x using free_induction with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy]
    | single x a => rw [freePair_basis, one_mul, finish]

end Family

/-- Given a shuffle algebra functor on simplicial commutative algebras over a commutative ring
and a cofibrant native coefficient module with action identified equivariantly with the
normalization of a levelwise flat simplicial module, the relative shuffle is a
quasi-isomorphism for every simplicial first factor over the same algebra. -/
theorem Coefficients.comparison_quasiIso {N : ShuffleAlgebraFunctor k}
    (P : Coefficients N V) (hV : V.Flat) (U : Family R) : QuasiIso (P.comparison U) :=
  P.quasiIso_of_free hV (fun {_} d _ _ _ hi hj =>
    (Family.retract d R).transfer P hi hj (P.discrete_exact _ _ _ _)) U

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
