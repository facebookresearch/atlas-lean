/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Reversal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.RingTheory.Ideal.Operations

/-! # The two front–back factors on a reversed triangle -/

noncomputable section

open CategoryTheory Convexity AlgebraicTopology AlexanderWhitney SingularReversal
open scoped Simplicial

namespace SingularReversalTriangleTest

private abbrev T := SimplexCategory.toTop₀.obj ⦋2⦌
private abbrev S := TopCat.toSSet.obj T
private abbrev tri : S _⦋2⦌ := (T.toSSetObjEquiv _).symm (ContinuousMap.id _)
private abbrev front (s : S _⦋2⦌) := frontFace S (p := 1) (q := 1) rfl s
private abbrev back (s : S _⦋2⦌) := backFace S (p := 1) (q := 1) rfl s
private abbrev weight (i : Fin 3) (s : S _⦋1⦌) :=
  ((T.toSSetObjEquiv _ s) (StdSimplex.single 0)).weights i

-- Only the correct order of the two edge functions detects both initial vertices.
-- With one odd degree on each side the signed degree-two value is -1, not +1.
example : (-1 : ℝ) * (weight 2 (front (simplex tri)) * weight 1 (back (simplex tri))) = -1 ∧
    weight 1 (front (simplex tri)) * weight 2 (back (simplex tri)) = 0 := by
  have hf : weight 1 (simplex (front tri)) = 1 := by
    change ((StdSimplex.single (0 : Fin 2) : StdSimplex ℝ _).map Fin.rev |>.map
      (frontInclusion 1 1 2 rfl)).weights 1 = 1
    rw [StdSimplex.map_single, StdSimplex.map_single]
    change (StdSimplex.single (1 : Fin 3) : StdSimplex ℝ _).weights 1 = 1; simp
  have hb : weight 2 (simplex (back tri)) = 1 := by
    change ((StdSimplex.single (0 : Fin 2) : StdSimplex ℝ _).map Fin.rev |>.map
      (backInclusion 1 1 2 rfl)).weights 2 = 1
    rw [StdSimplex.map_single, StdSimplex.map_single]
    change (StdSimplex.single (2 : Fin 3) : StdSimplex ℝ _).weights 2 = 1; simp
  constructor
  · have h := exchange (weight 1) (weight 2) tri
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
    change (-1 : ℝ) ^ 3 * _ = (-1) ^ 1 * (((-1) ^ 1 * weight 1 (simplex (front tri))) *
      ((-1) ^ 1 * weight 2 (simplex (back tri)))) at h
    rw [hf, hb, show (-1 : ℝ) ^ 3 = -1 by norm_num] at h
    simpa only [pow_one, mul_one, neg_one_mul, neg_neg] using h
  · apply mul_eq_zero_of_left
    change ((StdSimplex.single (0 : Fin 2) : StdSimplex ℝ _).map
      (frontInclusion 1 1 2 rfl) |>.map Fin.rev).weights 1 = 0
    rw [StdSimplex.map_single, StdSimplex.map_single]
    change (StdSimplex.single (2 : Fin 3) : StdSimplex ℝ _).weights 1 = 0; simp

-- In the ideal of even integers the inherited product is nonzero but has no unit.
-- This specialization would not elaborate if exchange required a unital ring.
private abbrev EvenZ := ↥(Ideal.span ({2} : Set ℤ))
private def two : EvenZ := ⟨2, Ideal.subset_span (by simp)⟩

example : (↑(two * two) : ℤ) = 4 ∧ ¬ ∃ u : EvenZ, ∀ x : EvenZ, u * x = x := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u, hu⟩
  have h : (u : ℤ) * 2 = 2 := congrArg Subtype.val (hu two)
  have hd : (2 : ℤ) ∣ u.val := Ideal.mem_span_singleton.mp u.property
  omega

example (a b : S _⦋1⦌ → EvenZ) :
    -(b (front (simplex tri)) * a (back (simplex tri))) =
      -((-a (simplex (front tri))) * (-b (simplex (back tri)))) := by
  have h := exchange a b tri
  change (-1 : ℤ) ^ 3 • _ = (-1 : ℤ) ^ 1 • (((-1 : ℤ) ^ 1 • _) * ((-1 : ℤ) ^ 1 • _)) at h
  simpa only [show (-1 : ℤ) ^ 3 = -1 by decide, pow_one, neg_one_zsmul] using h

end SingularReversalTriangleTest
