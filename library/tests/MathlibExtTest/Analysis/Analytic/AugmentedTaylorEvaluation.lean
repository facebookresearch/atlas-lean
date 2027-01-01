/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.AugmentedTaylorEvaluation
import MathlibExt.RingTheory.AugmentedWeilAlgebra.TruncatedTotalDegree
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Tests for analytic Taylor evaluation in augmented algebras

Over a complete field of characteristic zero, the examples compute the order-`1` Taylor map of a
product of two coordinates (the mixed term is lost), the compatibility with the order-change maps
and the augmentations, and the evaluation of `y ↦ y 0 * y 0` at `3 + X 0` in the one-variable
truncations of orders `2` and `1`: `9 + 6 X 0 + X 0 ^ 2` and `9 + 6 X 0`. They also check that the
evaluation does not depend on the chosen bound, that it commutes with an order-change map, the
Taylor formula, and the evaluation in an augmented Weil algebra together with its naturality along
a morphism.
-/

open MvPolynomial hiding X
open MvPolynomial.TruncatedTotalDegree CategoryTheory

namespace MathlibExtTest.Analysis.Analytic.AugmentedTaylorEvaluation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- The coordinate function `y ↦ y i` as a function analytic at `x`. -/
abbrev coord {σ : Type*} [Fintype σ] (x : σ → 𝕜) (i : σ) : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x :=
  ⟨fun y ↦ y i, (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x⟩

section Taylor

variable (x : Fin 2 → 𝕜)

example (k : ℕ) : taylor x k (coord x 0) = algebraMap 𝕜 _ (x 0) + X 0 := taylor_coord 0

/-- In order `1` the Taylor map of `y ↦ y 0 * y 1` forgets the mixed term `X 0 * X 1`. -/
example : taylor x 1 (coord x 0 * coord x 1) =
    algebraMap 𝕜 _ (x 0 * x 1) + algebraMap 𝕜 _ (x 0) * X 1 + algebraMap 𝕜 _ (x 1) * X 0 := by
  rw [map_mul, taylor_coord, taylor_coord]
  have h := X_mul_X_eq_zero (R := 𝕜) (0 : Fin 2) 1
  simp only [add_mul, mul_add, h, add_zero, map_mul]
  ring

example (f : analyticAtSubalgebra 𝕜 (Fin 2 → 𝕜) 𝕜 x) (k : ℕ) :
    augmentation (taylor x k f) = (f : (Fin 2 → 𝕜) → 𝕜) x :=
  augmentation_taylor f

example (f : analyticAtSubalgebra 𝕜 (Fin 2 → 𝕜) 𝕜 x) :
    truncate (by norm_num : 1 ≤ 2) (taylor x 2 f) = taylor x 1 f := by
  rw [← AlgHom.comp_apply, truncate_comp_taylor]

example (f : analyticAtSubalgebra 𝕜 (Fin 2 → 𝕜) 𝕜 x) (k : ℕ) :
    taylor x k f = mk k (∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x) :=
  taylor_apply f

example (f g : analyticAtSubalgebra 𝕜 (Fin 2 → 𝕜) 𝕜 x)
    (h : (f : (Fin 2 → 𝕜) → 𝕜) =ᶠ[nhds x] g) (k : ℕ) : taylor x k f = taylor x k g :=
  taylor_congr h

end Taylor

section Evaluation

/-- The point `3 + X 0` of the one-variable truncation of order `k`. -/
noncomputable abbrev w (k : ℕ) : Fin 1 → TruncatedTotalDegree (Fin 1) 𝕜 k :=
  fun _ ↦ algebraMap 𝕜 _ 3 + X 0

/-- In order `2`, `y ↦ y 0 * y 0` evaluates at `3 + X 0` to `9 + 6 X 0 + X 0 ^ 2`. -/
example : augmentation.analyticTaylorEval ker_augmentation_pow_succ (w (𝕜 := 𝕜) 2)
    (coord _ 0 * coord _ 0) = algebraMap 𝕜 _ 9 + 6 • X 0 + X 0 ^ 2 := by
  rw [map_mul, AlgHom.analyticTaylorEval_coord]
  simp only [w, nsmul_eq_mul, map_ofNat]
  ring

example : (X 0 : TruncatedTotalDegree (Fin 1) 𝕜 2) ^ 2 ≠ 0 := X_pow_ne_zero 0 le_rfl

/-- In order `1`, it evaluates to `9 + 6 X 0`. -/
example : augmentation.analyticTaylorEval ker_augmentation_pow_succ (w (𝕜 := 𝕜) 1)
    (coord _ 0 * coord _ 0) = algebraMap 𝕜 _ 9 + 6 • X 0 := by
  rw [map_mul, AlgHom.analyticTaylorEval_coord]
  have h : (X 0 : TruncatedTotalDegree (Fin 1) 𝕜 1) * X 0 = 0 := X_mul_X_eq_zero 0 0
  simp only [w, nsmul_eq_mul, map_ofNat, add_mul, mul_add, h, add_zero]
  ring

/-- Followed by the augmentation, evaluation is evaluation at the base point. -/
example (f : analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜
    (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i))) :
    augmentation (augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) f) =
      (f : (Fin 1 → 𝕜) → 𝕜) fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i) :=
  AlgHom.apply_analyticTaylorEval _ _ _ f

/-- The evaluation with the bound `5` equals that with the bound `2`. -/
example : augmentation.analyticTaylorEval
      (ker_augmentation_pow_eq_bot (σ := Fin 1) (R := 𝕜) (k := 2) (n := 5 + 1) (by norm_num))
      (w (𝕜 := 𝕜) 2) =
    augmentation.analyticTaylorEval ker_augmentation_pow_succ (w (𝕜 := 𝕜) 2) :=
  AlgHom.analyticTaylorEval_eq_of_le _ _ _ (by norm_num) _

example (f : analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜
    (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i))) :
    augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) f =
      aeval (fun i ↦ w 2 i - algebraMap 𝕜 _ (augmentation (w (𝕜 := 𝕜) 2 i)))
        (∑ m ∈ Finset.range (2 + 1), mvTaylorTerm m f fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i)) :=
  AlgHom.analyticTaylorEval_apply _ _ _ f

/-- The Taylor formula, for any function analytic at the base point. -/
example (f : analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜
    (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i))) :
    augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) f =
      ∑ m ∈ Finset.range (2 + 1), ∑ u : Fin m → Fin 1,
        algebraMap 𝕜 _ ((m.factorial : 𝕜)⁻¹ * iteratedFDeriv 𝕜 m f
          (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i)) fun j ↦ Pi.basisFun 𝕜 (Fin 1) (u j)) *
          ∏ j, (w 2 (u j) - algebraMap 𝕜 _ (augmentation (w (𝕜 := 𝕜) 2 (u j)))) :=
  AlgHom.analyticTaylorEval_eq_sum _ _ _ f

/-- Evaluation commutes with the order-change map from order `2` to order `1`. -/
example (f : analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜
    (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i))) :
    truncate (by norm_num : 1 ≤ 2)
        (augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) f) =
      augmentation.analyticTaylorEval (ker_augmentation_pow_succ (σ := Fin 1) (R := 𝕜) (k := 1))
        (fun i ↦ truncate (by norm_num : 1 ≤ 2) (w (𝕜 := 𝕜) 2 i))
        ⟨f, by simpa only [← AlgHom.comp_apply, augmentation_comp_truncate] using f.2⟩ :=
  AlgHom.map_analyticTaylorEval _ _ _ _ _ _
    (fun a ↦ by rw [← AlgHom.comp_apply, augmentation_comp_truncate]) f

example (f g : analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜
      (fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i)))
    (h : (f : (Fin 1 → 𝕜) → 𝕜) =ᶠ[nhds fun i ↦ augmentation (w (𝕜 := 𝕜) 2 i)] g) :
    augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) f =
      augmentation.analyticTaylorEval ker_augmentation_pow_succ (w 2) g :=
  AlgHom.analyticTaylorEval_congr _ _ _ h

end Evaluation

section WeilAlgebra

universe v

variable {K : Type v} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

/-- The one-variable truncations of orders `2` and `1` as augmented Weil algebras. -/
noncomputable abbrev W₂ : AugmentedWeilAlgebra.{0} K :=
  AugmentedWeilAlgebra.truncatedTotalDegree K (Fin 1) 2

noncomputable abbrev W₁ : AugmentedWeilAlgebra.{0} K :=
  AugmentedWeilAlgebra.truncatedTotalDegree K (Fin 1) 1

/-- The order-change morphism `W₂ ⟶ W₁`. -/
noncomputable abbrev g₂₁ : W₂ (K := K) ⟶ W₁ :=
  AugmentedWeilAlgebra.truncatedTotalDegreeTruncate (by norm_num)

/-- In `W₂`, the coordinate function evaluates to the chosen element. -/
example (a : (W₂ (K := K)).carrier) :
    (W₂ (K := K)).analyticTaylorEval (fun _ : Fin 1 ↦ a) (coord _ 0) = a :=
  AlgHom.analyticTaylorEval_coord _ _ _ 0

/-- Naturality along `g₂₁`. -/
example (a : (W₂ (K := K)).carrier)
    (f : analyticAtSubalgebra K (Fin 1 → K) K (fun _ ↦ (W₂ (K := K)).augmentation a)) :
    (AugmentedWeilAlgebra.forgetToCommAlgCat.map (g₂₁ (K := K))).hom
        ((W₂ (K := K)).analyticTaylorEval (fun _ : Fin 1 ↦ a) f) =
      (W₁ (K := K)).analyticTaylorEval
        (fun _ : Fin 1 ↦ (AugmentedWeilAlgebra.forgetToCommAlgCat.map (g₂₁ (K := K))).hom a)
        ⟨f, by
          have h : (fun _ : Fin 1 ↦ (W₁ (K := K)).augmentation
              ((AugmentedWeilAlgebra.forgetToCommAlgCat.map (g₂₁ (K := K))).hom a)) =
              fun _ ↦ (W₂ (K := K)).augmentation a :=
            funext fun _ ↦ DFunLike.congr_fun
              (AugmentedWeilAlgebra.augmentation_comm (g₂₁ (K := K))) a
          rw [h]
          exact f.2⟩ :=
  AugmentedWeilAlgebra.map_analyticTaylorEval _ _ f

end WeilAlgebra

end MathlibExtTest.Analysis.Analytic.AugmentedTaylorEvaluation
