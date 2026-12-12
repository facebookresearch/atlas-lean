/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.UnorderedTreeAlignment.Model
import Mathlib.Algebra.BigOperators.Fin

/-! Concrete common trees, with two independent gap projections and non-unit scores. -/

namespace UnorderedTreeAlignment.Tests

private def single {V : Type*} (x : V) : Block V := some (none, x)
private def fork : Shape 2 := fun _ ↦ 0
private def path : Shape 2 := fun i ↦ ⟨i.val, Nat.lt_succ_self _⟩
private def edge : Shape 1 := fun _ ↦ 0

private def weights : Scoring ℕ ℤ where
  similarity
    | some a, some b => if a = b then 11 else -7
    | some _, none => -4
    | none, some _ => -5
    | none, none => 99
  penalty := -3
  penalty_nonpos := by decide

private def labels : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
private def reversedLabels : Fin 2 → ℕ := fun i ↦ if i = 0 then 3 else 2

-- The two leaves with equal symbols are in opposite index orders. Both bijections are legal.
private def forkCode (cross : Bool) : Code 2 2 :=
  ⟨2, fork, fun i ↦ (single i,
    single (if cross && i == 1 then 2 else if cross && i == 2 then 1 else i))⟩

example : admissible true fork fork (forkCode true) = true ∧
    admissible true fork fork (forkCode false) = true := by decide
example : score weights labels reversedLabels (forkCode true) = 22 ∧
    score weights labels reversedLabels (forkCode false) = -14 := by decide

-- The middle row disappears only on the right. Its child is reattached to the right root.
private def gap : Code 2 1 := ⟨2, path, fun i ↦
  (single i, if i == 0 then single 0 else if i == 1 then none else single 1)⟩

private def gapMirror : Code 1 2 := ⟨2, path, fun i ↦ ((gap.2.2 i).2, (gap.2.2 i).1)⟩

example : admissible true path edge gap = true ∧ admissible true edge path gapMirror = true :=
  by decide
example : score weights labels (fun _ ↦ 6) gap = -11 ∧
    score weights (fun _ ↦ 6) labels gapMirror = -12 := by decide

-- Instead consume both consecutive arcs at once. The labels 2 and 3 compose to 6, the match
-- is 11, and the non-unit penalty is charged exactly once, not once per consumed arc.
private def joined : Code 2 1 := ⟨1, edge, fun i ↦
  (if i == 0 then single 0 else some (some 1, 2), single i)⟩

private def joinedMirror : Code 1 2 := ⟨1, edge, fun i ↦ ((joined.2.2 i).2, (joined.2.2 i).1)⟩

example : admissible true path edge joined = true ∧ admissible true edge path joinedMirror = true :=
  by decide
example : score weights labels (fun _ ↦ 6) joined = 8 ∧
    score weights (fun _ ↦ 6) labels joinedMirror = 8 := by decide

-- At the last row the two projections have different nearest occupied ancestors.
example : projectedParent? gap.2.1 (fun i ↦ (gap.2.2 i).1) 2 = some 1 ∧
    projectedParent? gap.2.1 (fun i ↦ (gap.2.2 i).2) 2 = some 0 := by decide

-- The score type does not force the label universe to coincide with that of the finite
-- vertices. The symbolic formula also tests the multiplication order without commutativity.
example {M : Type 1} [Monoid M] (x y z : M) (s : Scoring M ℤ) :
    score s (fun i ↦ if i = 0 then x else y) (fun _ ↦ z) joined =
      s.similarity (some (x * y)) (some z) + s.penalty := by
  -- State the two-row sum at the code's actual index type. Its size is definitionally two,
  -- but the unfolded score need not print or syntactically match `Fin 2`.
  have sumRows (f : Fin (joined.1.val + 1) → ℤ) : (Finset.univ.sum f) = f 0 + f 1 :=
    Fin.sum_univ_two (f : Fin 2 → ℤ)
  calc
    _ = 0 + (s.similarity (some (x * y)) (some z) + s.penalty) := by
      dsimp only [score]
      exact sumRows _
    _ = _ := zero_add _

-- This cannot join on the fork: vertices 1 and 2 are siblings, not successive arc ends.
example : admissible false fork edge joined = false := by decide

private def tips : Code 2 1 := ⟨0, fun i ↦ i.elim0, fun _ ↦ (single 2, single 1)⟩
example : admissible false path edge tips = true ∧ admissible true path edge tips = false ∧
    score weights labels (fun _ ↦ 6) tips = 0 := by decide

-- A local tree need not contain the original root, but cannot skip an input edge in its interior.
private def skipped : Code 2 1 := ⟨1, edge, fun i ↦ (single (if i == 0 then 0 else 2), single i)⟩
example : admissible false path edge skipped = false := by decide

-- The same two-row code cannot reuse a vertex, or hide a spare row as two gaps.
private def repeated : Code 1 1 := ⟨1, edge, fun i ↦ (single 0, single i)⟩
private def doubleGap : Code 1 1 := ⟨1, edge, fun i ↦
  if i == 0 then (single 0, single 0) else (none, none)⟩
example : admissible false edge edge repeated = false ∧
    admissible false edge edge doubleGap = false := by decide

-- Even a leading gap is coordinate-specific: contracting it on the right recovers a single
-- root. There is no arc to score on either side, even though the common tree has an edge.
private def twoRoots : Code 0 0 := ⟨1, edge, fun i ↦
  if i == 0 then (single 0, none) else (none, single 0)⟩
example : admissible true (fun i ↦ i.elim0) (fun i ↦ i.elim0) twoRoots = true ∧
    score weights (fun i ↦ i.elim0) (fun i ↦ i.elim0) twoRoots = 0 := by decide

-- Apply the maximum specification before specializing the tree sizes. Only the two small
-- certificates below are evaluated, never the finite set of all codes of these shapes.
private theorem witness_le_local {n m : ℕ} (t : Shape n) (u : Shape m)
    (left : Fin n → ℕ) (right : Fin m → ℕ) (c : Code n m) (v : ℤ)
    (ha : admissible false t u c = true) (hv : score weights left right c = v) :
    v ≤ optimum false t u weights left right (feasible_local_nonempty t u) := by
  classical
  have hc : c ∈ feasible false t u := by
    simpa only [feasible, Finset.mem_filter, Finset.mem_univ, true_and] using ha
  rw [← hv]
  exact (optimum_spec false t u weights left right (feasible_local_nonempty t u)).2 c hc

-- The joined alignment witnesses a lower bound on the maximum over all admissible codes.
example : 8 ≤ optimum false path edge weights labels (fun _ ↦ 6) (feasible_local_nonempty _ _) := by
  exact witness_le_local path edge labels (fun _ ↦ 6) joined 8 (by decide) (by decide)

end UnorderedTreeAlignment.Tests
