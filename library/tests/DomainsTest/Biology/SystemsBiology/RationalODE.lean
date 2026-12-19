/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RationalODE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open RationalODE MvPolynomial

-- The measured first derivative, not the output value, equals the undifferentiated input.
example {K : Type*} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (D : Derivation ℚ K K) (u : Fin 1 × ℕ → K) (y : Fin 1 → K) (h : D (y 0) = u (0, 0)) :
    X (Sum.inr (0, 1)) - X (Sum.inl (0, 0)) ∈ ioIdeal L (ioJets D u y) := by
  rw [ioIdeal, RingHom.mem_ker, map_sub]
  simp [ioJets, h]

-- A change equation can relate an algebraic new parameter to an original parameter.
example {K : Type*} [Field K] [CharZero K] {n d m : ℕ} (M : Point K 1 n d m) (b : K) :
    ((fun _ : Fin 1 => b), Fin.elim0) ∈ M.changes 1 0
      [[(1, [.inr (.inl 0), .inr (.inl 0)]), (-1, [.inl (.inl 0)])]] ↔ b * b = M.a 0 := by
  simp [Point.changes, evalTerms, assignment, List.ofFn_succ, ← sub_eq_add_neg, sub_eq_zero]

-- The rational syntax must not turn 0/0 into a constant output.
example (ρ : Slot → ℚ) : ¬ Represents [([], [])] ρ (fun _ : Fin 1 => 0) := by
  simp [Represents, evalTerms, List.ofFn_succ]

-- Repeated state slots encode powers and input orders are not collapsed in a new law.
example :
    let ρ := assignment (fun _ : Fin 1 => (3 : ℚ)) (fun _ : Fin 1 => 2)
      (fun ik : Fin 1 × ℕ => ik.2 + 1)
    evalTerms ρ [(1, [.inl 0, .inr (.inl 0), .inr (.inl 0)]), (-2, [.inr (.inr (0, 1))])] = 8 := by
  norm_num [assignment, evalTerms, List.ofFn_succ]

-- For a single state, the zero map passes the span test but is not a change of coordinates.
example {K : Type*} [Field K] [CharZero K] (M : Point K 0 1 0 1) :
    let w := fun _ : Fin 1 => (0 : K)
    Set.range w ⊆ Submodule.span (IntermediateField.adjoin ℚ (Set.range M.a)) (Set.range M.x) ∧
      ¬ M.IsLinearStateChange w := by
  refine ⟨?_, fun h => h.2.ne_zero 0 rfl⟩
  rintro _ ⟨i, rfl⟩
  exact Submodule.zero_mem _

-- A full-row-rank projection may retain just one of two generic states.
example {K : Type*} [Field K] [CharZero K] {p d m : ℕ} (M : Point K p 2 d m) :
    M.IsLinearStateChange (fun _ : Fin 1 => M.x 0) := by
  refine ⟨?_, LinearIndependent.of_subsingleton 0 ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨0, rfl⟩
  · exact M.independent.ne_zero (.inr (.inl 0))

-- A constant output with no parameters, states or inputs admits the identity change.
private def constantPoint : Point ℚ 0 0 0 1 where
  a := Fin.elim0
  x := Fin.elim0
  u := fun ik => Fin.elim0 ik.1
  y := fun _ => 3
  D := 0
  independent := algebraicIndependent_empty_type
  constant := fun i => Fin.elim0 i
  shift := fun i => Fin.elim0 i

example : constantPoint.Reparametrizes [] [([(3, [])], [(1, [])])]
    (r := 0) (s := 0) Fin.elim0 Fin.elim0 (Function.Embedding.refl _) 0 constantPoint.y := by
  simp [Point.Reparametrizes, constantPoint, Represents, evalTerms, List.ofFn_succ]
  rfl

-- A diagonal step contributes to the two-step path sum, as do returns from other states.
example (A : Matrix (Fin 3) (Fin 3) ℚ) :
    observability A (m := 1) (by decide) (by decide) 2 0 =
      A 0 0 * A 0 0 + A 0 1 * A 1 0 + A 0 2 * A 2 0 := by
  change (A ^ 2) 0 0 = _
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]

-- With two measured coordinates the first row after those measurements restarts at row zero.
example (A : Matrix (Fin 3) (Fin 3) ℚ) (j : Fin 3) :
    observability A (m := 2) (by decide) (by decide) 2 j = A 0 j := by
  change (A ^ 1) 0 j = _
  rw [pow_one]
