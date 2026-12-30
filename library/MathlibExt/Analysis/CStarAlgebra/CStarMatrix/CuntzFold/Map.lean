/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.CuntzFold
public import Mathlib.Algebra.Star.StarAlgHom

/-!
# Actual coefficient-map naturality of finite Cuntz folds

The first supplied family is a genuine algebraic family and the second is
exactly its coefficient image (so it satisfies the same relations). The
literal matrix fold and its inverse commute with that actual coefficient map,
which need only be a unital ring homomorphism commuting with star. These
characteristics are needed to build the all-positive-size stabilized quotient
and unitary maps.
No matrix equivalence, norm, quotient kernel or outcome model is an input.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators Matrix

namespace CuntzFamily

universe uS uR uT uI
variable {S : Type uS}
variable {R : Type uR} {T : Type uT} {ι : Type uI}
variable [Semiring R] [StarMul R] [SMul S R] [IsScalarTower S R R] [SMulCommClass S R R]
variable [Semiring T] [StarMul T] [SMul S T] [IsScalarTower S T T] [SMulCommClass S T T]
variable [Fintype ι] [DecidableEq ι]

/-- Let `R`, `T` be semirings whose stars are involutions reversing products, each with an
`S`-action compatible with multiplication on both sides. Let `ι` be finite with decidable equality
and let `f` be a unital ring homomorphism `R → T` commuting with star. Suppose `v : ι → R`
satisfies the Cuntz relations `star (v i) * v j = δij` and `∑ i, v i * star (v i) = 1`. If
`w i = f (v i)` for every `i`, then `w` satisfies the same two relations, and applying `f` to the
fold of any matrix agrees with folding the entrywise image using `w`. The symbol `δij` is one on
equal indices and zero otherwise. The case of an `S`-star-algebra hom `f : R →⋆ₐ[S] T` between
star `S`-algebras over a commutative semiring `S`, with the relations for `w` supplied separately,
is a special case.
-/
public theorem fold_map {F : Type*} [FunLike F R T] [RingHomClass F R T] [StarHomClass F R T]
    (f : F) (v : ι → R) (w : ι → T)
    (hVOrth : ∀ i j : ι, star (v i) * v j = if i = j then 1 else 0)
    (hVPartition : (∑ i : ι, v i * star (v i)) = 1)
    (hw : ∀ i : ι, w i = f (v i)) (X : CStarMatrix ι ι R) :
    fold S w
        (fun i j => by
          rw [hw i, hw j, ← map_star, ← map_mul, hVOrth i j]
          split_ifs <;> simp)
        (by simp only [hw, ← map_star, ← map_mul, ← map_sum, hVPartition, map_one])
        (X.map f) =
      f (fold S v hVOrth hVPartition X) := by
  simp only [fold_apply, CStarMatrix.map_apply, map_sum, map_mul, map_star, hw]

/-- Let `R`, `T` be semirings whose stars are involutions reversing products, each with an
`S`-action compatible with multiplication on both sides. Let `ι` be a finite index type with
decidable equality. Let `f` be a unital ring homomorphism `R → T` commuting with star. For
`v : ι → R`, `w : ι → T` and `z : R`. Assume `∀ i j : ι, star (v i) * v j = if i = j then 1 else
0`, `(∑ i : ι, v i * star (v i)) = 1` and `∀ i : ι, w i = f (v i)`; the two relations for `w`
follow. Every inverse matrix entry is the coefficient image of the source sandwich entry. The case
of an `S`-star-algebra hom `f : R →⋆ₐ[S] T` between star `S`-algebras over a commutative semiring
`S`, with the relations for `w` supplied separately, is a special case.
-/
public theorem fold_symm_map {F : Type*} [FunLike F R T] [RingHomClass F R T]
    [StarHomClass F R T] (f : F) (v : ι → R) (w : ι → T)
    (hVOrth : ∀ i j : ι, star (v i) * v j = if i = j then 1 else 0)
    (hVPartition : (∑ i : ι, v i * star (v i)) = 1)
    (hw : ∀ i : ι, w i = f (v i)) (z : R) :
    (fold S w
        (fun i j => by
          rw [hw i, hw j, ← map_star, ← map_mul, hVOrth i j]
          split_ifs <;> simp)
        (by simp only [hw, ← map_star, ← map_mul, ← map_sum, hVPartition, map_one])).symm (f z) =
      ((fold S v hVOrth hVPartition).symm z).map f := by
  apply CStarMatrix.ext
  intro i j
  simp only [fold_symm_apply_entry, CStarMatrix.map_apply, map_mul, map_star, hw]

end CuntzFamily
