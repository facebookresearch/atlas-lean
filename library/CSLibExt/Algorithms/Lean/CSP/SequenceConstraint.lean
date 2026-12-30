/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Row differencing for SEQUENCE constraints

Differencing a system whose columns are consecutive signed blocks makes the rows vertices
and the columns arcs. With a positive contribution at the tail, the resulting matrix is the
negative of `ArcNetwork.incidenceMatrix`.
-/

open Matrix MathlibExt.Combinatorics.Graph

namespace Cslib.Algorithms.Lean.SequenceConstraint

variable {m d : ℕ}

/-- Adjacent differences of a tuple padded by zero at both ends. At index $i$ subtract
entry $i-1$ from entry $i$, counting from zero and using zero outside the tuple. -/
@[expose] public def paddedDiff {V : Type*} [Zero V] [Sub V] (v : Fin m → V) : Fin (m + 1) → V :=
  Fin.snoc v 0 - Fin.cons 0 v

/-- Subtract each preceding original row from its successor, padding the matrix above
and below with zero rows. The result has one more row than the original matrix. -/
@[expose] public noncomputable def rowDifference (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin (m + 1)) (Fin d) ℝ :=
  Matrix.of (paddedDiff (fun i => A i))

private theorem block_entry (A : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) (p q : Fin m)
    (hpq : p ≤ q) (ε : ℝ) (h : ∀ i, A i j = if p ≤ i ∧ i ≤ q then ε else 0)
    (i : Fin (m + 1)) :
    rowDifference A i j = (if p.castSucc = i then ε else 0) - (if q.succ = i then ε else 0) := by
  have cur : (Fin.snoc (fun k => A k) 0 : Fin (m + 1) → Fin d → ℝ) i j =
      if p.castSucc ≤ i ∧ i < q.succ then ε else 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [not_lt.mpr (Fin.le_last q.succ)]
    · simp [h]
  have prev : (Fin.cons 0 (fun k => A k) : Fin (m + 1) → Fin d → ℝ) i j =
      if p.castSucc < i ∧ i ≤ q.succ then ε else 0 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp [h]
  simp only [rowDifference, of_apply, paddedDiff, Pi.sub_apply, cur, prev]
  have hlt := Fin.castSucc_lt_succ_iff.mpr hpq
  by_cases h₁ : p.castSucc = i
  · subst i
    simp [hlt, hlt.ne']
  by_cases h₂ : q.succ = i
  · subst i
    simp [hlt, hlt.ne]
  simp [h₁, h₂, Ne.symm h₂, le_iff_lt_or_eq]

private theorem paddedDiff_injective :
    Function.Injective (paddedDiff (m := m) (V := ℝ)) := by
  intro x y h
  have step (i : Fin (m + 1)) :
      (Fin.cons 0 x : Fin (m + 1) → ℝ) i = (Fin.cons 0 y : Fin (m + 1) → ℝ) i := by
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
      have e := congrFun h k.castSucc
      simp only [paddedDiff, Pi.sub_apply, Fin.snoc_castSucc, ih, sub_left_inj] at e
      simpa using e
  funext i
  simpa using step i.succ

private theorem same_solutions (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : Fin d → ℝ) : rowDifference A *ᵥ x = paddedDiff b ↔ A *ᵥ x = b := by
  have e : rowDifference A *ᵥ x = paddedDiff (A *ᵥ x) := by
    funext i
    change paddedDiff (fun k => A k) i ⬝ᵥ x = paddedDiff (A *ᵥ x) i
    rw [paddedDiff, Pi.sub_apply, sub_dotProduct, paddedDiff, Pi.sub_apply]
    congr 1
    · cases i using Fin.lastCases <;> simp [mulVec]
    · cases i using Fin.cases <;> simp [mulVec]
  rw [e, paddedDiff_injective.eq_iff]

/-- Let $A$ be a real $m$ by $d$ matrix and $b$ a real vector of length $m$, with $m,d>0$.
In each column $j$ suppose that rows $p_j$ through $q_j$ form a nonempty block of entries
equal to a sign $\varepsilon_j \in \{-1,1\}$ and all other entries are zero. Take simultaneous
adjacent differences of the original rows of $A$ and entries of $b$, padding each end with zero.

The new and old systems have the same real solutions and the same integral solutions.
Column $j$ of the new matrix has $\varepsilon_j$ at $p_j$, $-\varepsilon_j$ at $q_j+1$ and zero
elsewhere. A block ending in the last original row exits in the added row. The resulting matrix
is the negative of `ArcNetwork.incidenceMatrix` for a directed multigraph on the $m+1$ rows.
Each column is a separate arc from its $+1$ row to its $-1$ row, even for coincident endpoints.

Source: M. J. Maher, N. Narodytska, C.-G. Quimper and T. Walsh, *Flow-based propagators
for the SEQUENCE and related global constraints*, Principles and Practice of Constraint
Programming – CP 2008, Lecture Notes in Computer Science 5202 (2008), 159–174,
doi:10.1007/978-3-540-85958-1_11; arXiv:0909.4452v1, §4, p. 4, consecutive-ones matrix
transformation (not read; unverified). -/
public theorem row_differencing [NeZero m] [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (p q : Fin d → Fin m) (ε : Fin d → ℝ) (hpq : ∀ j, p j ≤ q j)
    (hsign : ∀ j, ε j = 1 ∨ ε j = -1)
    (hA : ∀ i j, A i j = if p j ≤ i ∧ i ≤ q j then ε j else 0) :
    (∀ x : Fin d → ℝ, rowDifference A *ᵥ x = paddedDiff b ↔ A *ᵥ x = b) ∧
    (∀ x : Fin d → ℤ, rowDifference A *ᵥ (fun j => (x j : ℝ)) = paddedDiff b ↔
      A *ᵥ (fun j => (x j : ℝ)) = b) ∧
    (∀ i j, rowDifference A i j =
      (if (p j).castSucc = i then ε j else 0) - (if (q j).succ = i then ε j else 0)) ∧
    ∃ tail head : Fin d → Fin (m + 1), (∀ j, tail j ≠ head j) ∧
      rowDifference A = -ArcNetwork.incidenceMatrix tail head := by
  have entry := fun i j => block_entry A j (p j) (q j) (hpq j) (ε j) (fun k => hA k j) i
  refine ⟨same_solutions A b, fun x => same_solutions A b _, entry,
    fun j => if ε j = 1 then (p j).castSucc else (q j).succ,
    fun j => if ε j = 1 then (q j).succ else (p j).castSucc, ?_, ?_⟩
  · intro j
    have hne := (Fin.castSucc_lt_succ_iff.mpr (hpq j)).ne
    dsimp only
    split
    exacts [hne, hne.symm]
  · ext i j
    rw [entry, Matrix.neg_apply, ArcNetwork.incidenceMatrix, neg_sub]
    rcases hsign j with e | e
    · simp [e]
    · simp [e, (neg_lt_self (zero_lt_one : (0 : ℝ) < 1)).ne]
      split_ifs <;> simp

end Cslib.Algorithms.Lean.SequenceConstraint
