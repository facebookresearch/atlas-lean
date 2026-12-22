/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.IntegerHullBitSize
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for integer hulls and bit sizes of polyhedra

Concrete bit sizes of integers, rationals, vectors and inequalities; the interval
`0 ≤ x ≤ 3/2` of `ℚ¹`, whose integer hull `[0, 1]` is strictly smaller and, by the main theorem,
again a rational polyhedron; and the integer polyhedron `[0, 1]`, whose facet and vertex sizes
are bounded by explicit descriptions and which gets a generator representation by integer
vectors.
-/

namespace CSLibExtTest.Foundations.Semantics.LinearLoop.IntegerHullBitSize

open Cslib.Semantics.LinearLoop
open scoped Matrix Pointwise

/-! ### Bit sizes -/

-- `‖0‖ = 1` and `‖5‖ = ‖-5‖ = 1 + ⌈log₂ 6⌉ = 4`.
example : intBitSize 0 = 1 := by decide
example : intBitSize 5 = 4 := by decide
example : intBitSize (-5) = 4 := by decide

-- An integer keeps its size; `‖1/2‖ = 1 + ⌈log₂ 2⌉ + ⌈log₂ 3⌉ = 4` and
-- `‖-3/4‖ = 1 + ⌈log₂ 4⌉ + ⌈log₂ 5⌉ = 6`.
example : ratBitSize 5 = 4 := by decide
example : ratBitSize (1 / 2) = 4 := by decide +kernel
example : ratBitSize (-3 / 4) = 6 := by decide +kernel

-- `‖(1/2, 3)‖ = 2 + 4 + 3 = 9`, and `x₀ - x₁ ≤ 0` has size `1 + ‖0‖ + ‖(1, -1)‖ = 1 + 1 + 6 = 8`.
example : vecBitSize ![1 / 2, 3] = 9 := by decide +kernel
example : ineqBitSize ![1, -1] 0 = 8 := by decide

/-! ### Integer points -/

example : (fun _ ↦ 2 : Fin 1 → ℚ) ∈ integerPoints 1 := ⟨fun _ ↦ 2, by simp⟩

example : (fun _ ↦ 1 / 2 : Fin 1 → ℚ) ∉ integerPoints 1 := by
  rintro ⟨z, hz⟩
  have h := congrFun hz 0
  have h1 : (0 : ℚ) < z 0 := by norm_num at h; linarith
  have h2 : (z 0 : ℚ) < 1 := by norm_num at h; linarith
  have h3 : (0 : ℤ) < z 0 := by exact_mod_cast h1
  have h4 : z 0 < (1 : ℤ) := by exact_mod_cast h2
  omega

/-! ### The interval `0 ≤ x ≤ 3/2` and its integer hull `[0, 1]` -/

/-- The interval `0 ≤ x ≤ 3/2` of `ℚ¹`, as the system `2 x ≤ 3`, `-x ≤ 0`. -/
private def halfInterval : Set (Fin 1 → ℚ) := {x | !![2; -1] *ᵥ x ≤ ![3, 0]}

private theorem isRationalPolyhedron_halfInterval : IsRationalPolyhedron halfInterval :=
  ⟨2, !![2; -1], ![3, 0], rfl⟩

private theorem mem_halfInterval_iff (x : Fin 1 → ℚ) :
    x ∈ halfInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 3 / 2 := by
  simp only [halfInterval, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

-- `3/2` lies in the interval but not in its integer hull, which lies in `x ≤ 1`.
example : (fun _ ↦ 3 / 2 : Fin 1 → ℚ) ∈ halfInterval := by
  rw [mem_halfInterval_iff]
  norm_num

example : (fun _ ↦ 3 / 2 : Fin 1 → ℚ) ∉ integerHull halfInterval := by
  intro h
  have hsub : integerHull halfInterval ⊆ {x : Fin 1 → ℚ | x 0 ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨hx, z, rfl⟩
      rw [mem_halfInterval_iff] at hx
      have h₁ : (z 0 : ℚ) < 2 := by linarith [hx.2]
      have h₂ : z 0 < 2 := by exact_mod_cast h₁
      have h₃ : z 0 ≤ 1 := by omega
      show (z 0 : ℚ) ≤ 1
      exact_mod_cast h₃
    · intro x hx y hy a b ha hb hab
      have hx' : x 0 ≤ 1 := hx
      have hy' : y 0 ≤ 1 := hy
      show a * x 0 + b * y 0 ≤ 1
      nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  have := hsub h
  norm_num at this

-- `1/2` is the midpoint of the integer points `0` and `1` of the interval.
example : (fun _ ↦ 1 / 2 : Fin 1 → ℚ) ∈ integerHull halfInterval := by
  have h₀ : (fun _ ↦ 0 : Fin 1 → ℚ) ∈ halfInterval ∩ integerPoints 1 :=
    ⟨by rw [mem_halfInterval_iff]; norm_num, ⟨fun _ ↦ 0, by simp⟩⟩
  have h₁ : (fun _ ↦ 1 : Fin 1 → ℚ) ∈ halfInterval ∩ integerPoints 1 :=
    ⟨by rw [mem_halfInterval_iff]; norm_num, ⟨fun _ ↦ 1, by simp⟩⟩
  have := convex_convexHull ℚ (halfInterval ∩ integerPoints 1) (subset_convexHull ℚ _ h₀)
    (subset_convexHull ℚ _ h₁) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  change _ ∈ convexHull ℚ (halfInterval ∩ integerPoints 1)
  convert this using 1
  funext i
  simp

-- The main theorem makes the integer hull a rational polyhedron.
example : IsRationalPolyhedron (integerHull halfInterval) :=
  (isRationalPolyhedron_integerHull_and_isLeast_sizes halfInterval
    isRationalPolyhedron_halfInterval).1

-- Its lowest-terms clause, at `-3/4`.
example : ratBitSize ((-3 : ℤ) / (4 : ℕ)) = 1 + Nat.clog 2 4 + Nat.clog 2 5 :=
  (isRationalPolyhedron_integerHull_and_isLeast_sizes halfInterval
    isRationalPolyhedron_halfInterval).2.2.1 (-3) 4 (by norm_num) (by decide)

/-! ### The integer polyhedron `[0, 1]` -/

/-- The interval `0 ≤ x ≤ 1` of `ℚ¹`, as the system `x ≤ 1`, `-x ≤ 0`. -/
private def unitInterval : Set (Fin 1 → ℚ) := {x | !![1; -1] *ᵥ x ≤ ![1, 0]}

private theorem mem_unitInterval_iff (x : Fin 1 → ℚ) :
    x ∈ unitInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [unitInterval, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct]
  exact And.comm

private theorem convex_unitInterval : Convex ℚ unitInterval := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitInterval_iff] at hx hy ⊢
  show 0 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

private theorem isIntegerPolyhedron_unitInterval : IsIntegerPolyhedron unitInterval := by
  refine ⟨⟨2, !![1; -1], ![1, 0], rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · exact convexHull_min Set.inter_subset_left convex_unitInterval
  · intro x hx
    rw [mem_unitInterval_iff] at hx
    have h₀ : (fun _ ↦ 0 : Fin 1 → ℚ) ∈ unitInterval ∩ integerPoints 1 :=
      ⟨by rw [mem_unitInterval_iff]; norm_num, ⟨fun _ ↦ 0, by simp⟩⟩
    have h₁ : (fun _ ↦ 1 : Fin 1 → ℚ) ∈ unitInterval ∩ integerPoints 1 :=
      ⟨by rw [mem_unitInterval_iff]; norm_num, ⟨fun _ ↦ 1, by simp⟩⟩
    have := convex_convexHull ℚ (unitInterval ∩ integerPoints 1) (subset_convexHull ℚ _ h₀)
      (subset_convexHull ℚ _ h₁) (a := 1 - x 0) (b := x 0) (by linarith) hx.1 (by ring)
    change _ ∈ convexHull ℚ (unitInterval ∩ integerPoints 1)
    convert this using 1
    funext i
    fin_cases i
    simp

-- The description `x ≤ 1`, `-x ≤ 0` has inequalities of sizes `6` and `5`, so the facet size of
-- `[0, 1]` is at most `6`; it is at least the dimension `1`.
example : 1 ≤ facetSize unitInterval ∧ facetSize unitInterval ≤ 6 := by
  have h := (isRationalPolyhedron_integerHull_and_isLeast_sizes unitInterval
    isIntegerPolyhedron_unitInterval.1).2.2.2.1
  exact ⟨h.1.1, h.2 ⟨by norm_num, 2, !![1; -1], ![1, 0], rfl, by decide⟩⟩

/-- The generators `0` and `1` of `[0, 1]`, of sizes `2` and `3`. -/
private def unitPoints : Fin 2 → Fin 1 → ℚ := ![fun _ ↦ 0, fun _ ↦ 1]

/-- No rays. -/
private def noRays : Fin 0 → Fin 1 → ℚ := Fin.elim0

private theorem unitInterval_eq :
    unitInterval = convexHull ℚ (Set.range unitPoints) +
      (PointedCone.hull ℚ (Set.range noRays) : Set (Fin 1 → ℚ)) := by
  have hcone : (PointedCone.hull ℚ (Set.range noRays) : Set (Fin 1 → ℚ)) = {0} := by
    simp [noRays, Set.range_eq_empty]
  rw [hcone, Set.add_singleton]
  simp only [add_zero, Set.image_id']
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ convex_unitInterval)
  · rw [mem_unitInterval_iff] at hx
    have := convex_convexHull ℚ (Set.range unitPoints) (subset_convexHull ℚ _ ⟨0, rfl⟩)
      (subset_convexHull ℚ _ ⟨1, rfl⟩) (a := 1 - x 0) (b := x 0) (by linarith) hx.1 (by ring)
    convert this using 1
    funext i
    fin_cases i
    simp [unitPoints]
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [unitPoints, mem_unitInterval_iff]

-- With them, the vertex size of `[0, 1]` is at most `3`; it is at least the dimension `1`.
example : 1 ≤ vertexSize unitInterval ∧ vertexSize unitInterval ≤ 3 := by
  have h := (isRationalPolyhedron_integerHull_and_isLeast_sizes unitInterval
    isIntegerPolyhedron_unitInterval.1).2.2.2.2
  refine ⟨h.1.1, h.2 ⟨by norm_num, 2, 0, unitPoints, noRays, unitInterval_eq, by decide,
    fun j ↦ j.elim0, fun _ ↦ ⟨fun i ↦ ?_, fun j ↦ j.elim0⟩⟩⟩
  fin_cases i
  · exact ⟨fun _ ↦ 0, by simp [unitPoints]⟩
  · exact ⟨fun _ ↦ 1, by simp [unitPoints]⟩

-- The vertex size of `[0, 1]` is attained by a representation with integer generators.
example : ∃ (k l : ℕ) (x : Fin k → Fin 1 → ℚ) (y : Fin l → Fin 1 → ℚ),
    unitInterval = convexHull ℚ (Set.range x) +
      (PointedCone.hull ℚ (Set.range y) : Set (Fin 1 → ℚ)) ∧
    (∀ i, x i ∈ integerPoints 1) ∧ ∀ j, y j ∈ integerPoints 1 := by
  obtain ⟨-, k, l, x, y, h, -, -, hint⟩ :=
    (isRationalPolyhedron_integerHull_and_isLeast_sizes unitInterval
      isIntegerPolyhedron_unitInterval.1).2.2.2.2.1
  exact ⟨k, l, x, y, h, hint isIntegerPolyhedron_unitInterval⟩

end CSLibExtTest.Foundations.Semantics.LinearLoop.IntegerHullBitSize
