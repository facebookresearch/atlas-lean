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
# SOLITAIRE UNO: definitions

The definitions of `WantedExt.Complexity.NPComplete.SolitaireUnoWanted`, moved here so that proofs
in `CSLibExt` can import them.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.SolitaireUno

/-- An instance `(c, b, C)`: the number of colors `c`, the number of numbers `b`, and the cards
`(color, number)` of the multiset `C`. -/
abbrev SolitaireUnoInstance := ℕ × ℕ × List (ℕ × ℕ)

/-- Well-formedness: every card has a color in `{1, …, c}` and a number in `{1, …, b}`. -/
def WellFormed (i : SolitaireUnoInstance) : Prop :=
  ∀ t ∈ i.2.2, 1 ≤ t.1 ∧ t.1 ≤ i.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ i.2.1

/-- All the cards can be played: some ordering of the multiset of cards has each card matching
the one before it in color or in number. -/
def SolitaireUnoFeasible (i : SolitaireUnoInstance) : Prop :=
  ∃ s : List (ℕ × ℕ), s.Perm i.2.2 ∧ s.IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2

open Classical in
/-- SOLITAIRE UNO as a decision problem over bitstrings. -/
noncomputable def solitaireUnoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SolitaireUnoInstance) x with
  | some i => decide (WellFormed i ∧ SolitaireUnoFeasible i)
  | none => false

/-- **Well-formed instances, unfolded.** An instance $(c, b, C)$ of SOLITAIRE UNO is well formed
exactly when every card of $C$ has its color in $\{1, \dots, c\}$ and its number in
$\{1, \dots, b\}$.

Source: derived here. -/
theorem wellFormed_iff (i : SolitaireUnoInstance) :
    WellFormed i ↔ ∀ t ∈ i.2.2, 1 ≤ t.1 ∧ t.1 ≤ i.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ i.2.1 := by
  unfold WellFormed
  exact Iff.rfl

/-- **Feasible instances, unfolded.** An instance $(c, b, C)$ of SOLITAIRE UNO is feasible exactly
when some rearrangement of the list of cards $C$ has each card matching the one before it in color
or in number.

Source: derived here. -/
theorem solitaireUnoFeasible_iff (i : SolitaireUnoInstance) :
    SolitaireUnoFeasible i ↔
      ∃ s : List (ℕ × ℕ), s.Perm i.2.2 ∧ s.IsChain fun t t' => t'.1 = t.1 ∨ t'.2 = t.2 := by
  unfold SolitaireUnoFeasible
  exact Iff.rfl

/-- **The decision problem, unfolded.** SOLITAIRE UNO accepts a bitstring $x$ exactly when $x$
decodes, under the canonical bitstring encoding, to an instance that is well formed and feasible.

Source: derived here. -/
theorem solitaireUnoDec_eq_true_iff (x : List Bool) :
    solitaireUnoDec x = true ↔
      ∃ i, MetaMathlibExt.BitstringEncoding.bitDecode (α := SolitaireUnoInstance) x = some i ∧
        WellFormed i ∧ SolitaireUnoFeasible i := by
  unfold solitaireUnoDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode (α := SolitaireUnoInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.SolitaireUno
