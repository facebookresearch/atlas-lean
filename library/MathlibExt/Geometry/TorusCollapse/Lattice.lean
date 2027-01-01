/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Integer translations in Euclidean space

Every orbit has a representative in a fixed compact ball, and bounded
balls meet the lattice in finite sets. Both facts apply also in dimension
zero.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The standard integral lattice map in dimension `n`. -/
@[expose] public noncomputable def shift : (Fin n → ℤ) →+ E(n) where
  toFun k := WithLp.toLp 2 (fun i => (k i : ℝ))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Each coordinate of an integer translation is the corresponding real cast. -/
public theorem shift_apply (k : Fin n → ℤ) (i : Fin n) : shift k i = k i := rfl

/-- The integer lattice map is injective. -/
public theorem shift_injective : Function.Injective (shift (n := n)) := by
  intro a b h
  funext i
  have he := congrArg (fun v : E(n) => v i) h
  exact_mod_cast (show (a i : ℝ) = b i from he)

/-- The fiber condition in coordinates is equivalent to translation
by an integer vector, with the second point as origin. -/
public theorem shift_iff (x y : E(n)) :
    (∃ k : Fin n → ℤ, ∀ i, x i - y i = k i) ↔ ∃ k : Fin n → ℤ, x = y + shift k := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k, ?_⟩
    ext i
    change x i = y i + (k i : ℝ)
    linarith [h i]
  · rintro ⟨k, rfl⟩
    exact ⟨k, fun i => by simp [shift_apply]⟩

/-- Every point can be shifted into the closed ball of radius `√n` at zero. -/
public theorem lattice_representative (x : E(n)) :
    ∃ k : Fin n → ℤ, x - shift k ∈ Metric.closedBall (0 : E(n)) (Real.sqrt n) := by
  let k := fun i => ⌊x i⌋
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin n) : ((x - shift k) i) ^ 2 ≤ (1 : ℝ) := by
    change (x i - (⌊x i⌋ : ℝ)) ^ 2 ≤ 1
    nlinarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The set of integer vectors whose image has norm bounded by a fixed
real number is finite by `ZSpan.setFinite_inter`. -/
public theorem shift_finite (n : ℕ) (R : ℝ) : {k : Fin n → ℤ | ‖shift k‖ ≤ R}.Finite := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : E(n))) (r := R))
  apply (hf.preimage shift_injective.injOn).subset
  intro k hk
  refine ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]), ?_⟩
  rw [SetLike.mem_coe, b.mem_span_iff_repr_mem ℤ]
  intro i
  exact ⟨k i, by simp [b, shift_apply]⟩

end MathlibExt.Geometry.TorusCollapse
