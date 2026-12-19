/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatchingTest
import Mathlib.Algebra.Field.ZMod

/-!
# Bipartite matching and finite-grid examples

These examples distinguish the symbolic test from the ordinary determinant of a 0–1 matrix,
and distinguish a left-to-right edge variable from the square of an undirected edge variable.
-/

namespace Cslib.Algorithms.Lean.Matrix.EdmondsMatchingTestChecks

private abbrev complete (n : ℕ) : Fin n → Fin n → Prop := fun _ _ => True

-- The empty bijection is a perfect matching and the empty determinant is one.
example : edmondsDet (complete 0) ℤ = 1 := by simp [edmondsDet, _root_.Matrix.det_isEmpty]

-- A lone left-to-right edge contributes the draw itself, not a square.
example {R : Type*} [CommRing R] (f : Fin 1 × Fin 1 → R) :
    MvPolynomial.eval f (edmondsDet (complete 1) R) = f (0, 0) := by
  simp [eval_edmondsDet, complete]

-- Over the integers, the n=1 probability bound is attained whenever the sampling set contains 0.
private theorem single_edge_fraction (S : Finset ℤ) (hS : 0 ∈ S) :
    edmondsSingularFraction (complete 1) S = 1 / (S.card : ℚ≥0) := by
  classical
  let _ : Subsingleton (Fin (1 * 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have bad : ((Fintype.piFinset fun _ : Fin (1 * 1) => S).filter fun f =>
      (_root_.Matrix.of fun i j : Fin 1 => if complete 1 i j then f (finProdFinEquiv (i, j))
        else 0).det = 0) = {fun _ => 0} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
      _root_.Matrix.det_fin_one, _root_.Matrix.of_apply, complete, ite_true]
    constructor
    · rintro ⟨_, h⟩
      funext j
      exact (congrArg f (Subsingleton.elim j (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))).trans h
    · rintro rfl
      exact ⟨fun _ => hS, rfl⟩
  simpa [edmondsSingularFraction, complete] using congrArg
    (fun b : Finset (Fin (1 * 1) → ℤ) => (b.card : ℚ≥0) / (S.card : ℚ≥0)) bad

example : edmondsSingularFraction (complete 1) ({0, 2} : Finset ℤ) = 1 / 2 := by
  rw [single_edge_fraction _ (by simp)]
  simp

-- K₂,₂ has two perfect matchings: setting every edge to one gives zero in characteristic two,
-- while the symbolic determinant is still nonzero there. Parity of the matching count is not
-- a substitute for the theorem.
example : edmondsDet (complete 2) (ZMod 2) ≠ 0 ∧
    MvPolynomial.eval (fun _ => 1) (edmondsDet (complete 2) (ZMod 2)) = 0 := by
  constructor
  · exact (edmondsDet_ne_zero_iff _ _).mpr ⟨Equiv.refl _, fun _ => trivial⟩
  · simp [eval_edmondsDet, _root_.Matrix.det_fin_two, complete]

-- Two different columns are constrained to the same row. Every row and column has an edge,
-- but there is no perfect matching, so not even an adversarial substitution is nonsingular.
private def blocked (i j : Fin 3) : Prop := j = 2 ∨ i = 0
private instance : DecidableRel blocked := fun i j => inferInstanceAs (Decidable (j = 2 ∨ i = 0))

private theorem blocked_no_matching : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ j, blocked (σ j) j := by
  rintro ⟨σ, h⟩
  have hz : σ 0 = 0 := (h 0).resolve_left (by decide)
  have ho : σ 1 = 0 := (h 1).resolve_left (by decide)
  exact (by decide : (0 : Fin 3) ≠ 1) (σ.injective (hz.trans ho.symm))

example {R : Type*} [CommRing R] [Nontrivial R] (f : Fin 3 × Fin 3 → R) :
    (_root_.Matrix.of fun i j => if blocked i j then f (i, j) else 0).det = 0 :=
  evaluated_edmondsDet_eq_zero_of_no_matching _ blocked_no_matching f

end Cslib.Algorithms.Lean.Matrix.EdmondsMatchingTestChecks
