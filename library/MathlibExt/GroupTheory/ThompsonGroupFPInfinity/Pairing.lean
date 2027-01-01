/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Pairing split cubes in gap coordinates

The first gap is the first leaf index. Each subsequent gap counts the unused
leaves strictly between consecutive indices. In these coordinates matching
replaces `0, t` by `t+2` after the longest initial run of ones.
-/

@[expose] public section

namespace ThompsonCubical

/-- Recover the increasing leaf indices from a list of gaps, starting at `base`. -/
def indices (base : ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: l => (base + t) :: indices (base + t + 1) l

private theorem lower_indices (base : ℕ) (l : List ℕ) : ∀ i ∈ indices base l, base ≤ i := by
  induction l generalizing base with
  | nil => simp [indices]
  | cons t l ih =>
    rw [indices, List.forall_mem_cons]
    exact ⟨by omega, fun j hj ↦ Nat.le_trans (by omega) (ih (base + t + 1) j hj)⟩

/-- Gap coordinates always describe a strictly increasing list. -/
theorem indices_pairwise (base : ℕ) (l : List ℕ) : (indices base l).Pairwise (· < ·) := by
  induction l generalizing base with
  | nil => exact .nil
  | cons t l ih =>
    rw [indices, List.pairwise_cons]
    exact ⟨lower_indices (base + t + 1) l, ih _⟩

/-- A cell is critical or is paired to a specific cell one dimension lower or higher. -/
inductive Match where
  | critical
  | upper (partner : List ℕ)
  | lower (partner : List ℕ)
  deriving DecidableEq

/-- Restore a common neutral coordinate to a matching decision. -/
def Match.consOne : Match → Match
  | .critical => .critical
  | .upper l => .upper (1 :: l)
  | .lower l => .lower (1 :: l)

/-- Match a cell to its partner, recording whether it is upper or lower in its pair. -/
def pairing : List ℕ → Match
  | [] | [0] => .critical
  | 0 :: t :: l => .upper ((t + 2) :: l)
  | 1 :: l => (pairing l).consOne
  | (t + 2) :: l => .lower (0 :: t :: l)

/-- The two matching operations undo one another. -/
theorem pairing_inverse (l : List ℕ) :
    (∀ k, pairing l = .upper k → pairing k = .lower l) ∧
    (∀ k, pairing l = .lower k → pairing k = .upper l) := by
  induction l with
  | nil => simp [pairing]
  | cons t l ih =>
    match t with
    | 0 => cases l <;> simp [pairing]
    | 1 =>
      cases e : pairing l with
      | critical => simp [pairing, e, Match.consOne]
      | upper k => simp [pairing, e, Match.consOne, ih.1 k e]
      | lower k => simp [pairing, e, Match.consOne, ih.2 k e]
    | t + 2 => simp [pairing]

/-- In each positive dimension, precisely two cells are unmatched. -/
theorem critical_iff (n : ℕ) {l : List ℕ} (hl : l.length = n + 1) :
    pairing l = .critical ↔ l = List.replicate n 1 ++ [0] ∨ l = List.replicate (n + 1) 1 := by
  induction n generalizing l with
  | zero =>
    match l with
    | [t] => cases t with
      | zero => simp [pairing]
      | succ t => cases t <;> simp [pairing, Match.consOne]
    | [] | _ :: _ :: _ => simp at hl
  | succ n ih =>
    match l with
    | [] => simp at hl
    | t :: k =>
      have hk : k.length = n + 1 := by simpa using hl
      cases t with
      | zero => cases k <;> simp_all [pairing, List.replicate_succ]
      | succ t =>
        cases t with
        | zero =>
          simp only [pairing, List.replicate_succ, List.cons_append, List.cons.injEq,
            true_and]
          have step : (pairing k).consOne = .critical ↔ pairing k = .critical := by
            cases pairing k <;> simp [Match.consOne]
          simpa only [List.replicate_succ] using step.trans (ih hk)
        | succ t => simp [pairing, List.replicate_succ]

end ThompsonCubical
