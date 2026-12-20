/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# CIRCULAR CONSECUTIVE SETS: definitions

A word may use a symbol more than once. Each listed set, however, has distinct symbols,
and must appear in some order as a block of the doubled word. The doubling allows a block
to cross the boundary between the last and first symbols. Failed decodings and malformed
instances are rejected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

/-- An instance: the alphabet size `s` (symbols `0, ..., s - 1`), the subsets `Σᵢ` (each a list
of symbols), and the bound `K`. -/
abbrev CircularConsecutiveSetsInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: every subset lists distinct symbols of the alphabet, and
`K` is positive. -/
def WellFormed (i : CircularConsecutiveSetsInstance) : Prop :=
  (∀ S ∈ i.2.1, S.Nodup ∧ ∀ x ∈ S, x < i.1) ∧ 0 < i.2.2

/-- Some string `w` over the alphabet with `|w| ≤ K` has, for each subset `Σᵢ`, a contiguous
block of `ww` that is a permutation of `Σᵢ`. -/
def CircularConsecutiveSetsFeasible (i : CircularConsecutiveSetsInstance) : Prop :=
  ∃ w : List ℕ, w.length ≤ i.2.2 ∧ (∀ x ∈ w, x < i.1) ∧
    ∀ S ∈ i.2.1, ∃ b : List ℕ, b <:+: w ++ w ∧ b.Perm S

open Classical in
/-- CIRCULAR CONSECUTIVE SETS as a decision problem over bitstrings. -/
noncomputable def circularConsecutiveSetsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := CircularConsecutiveSetsInstance) x with
  | some i => decide (WellFormed i ∧ CircularConsecutiveSetsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
