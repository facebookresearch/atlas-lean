/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/VariableWL.lean`, lines 9–77
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
The source file and the repository's license file name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: the machine model, run and output definitions and the complexity
predicates of that file (`Motion` through `EXPTIMEComplete`), restated here as `Action`,
`Machine`, `Configuration`, `wordTape`, `ComputationModel` and the specification of
`finite_multitape_computations`.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Data.Int.Basic

/-!
# Finite multitape computations with full-tape binary output

This module defines `finite_multitape_computations`: the multitape machine model with full-tape
binary output, its runs, and its exponential-time, polynomial-time reduction and
exponential-time completeness predicates.
-/

public section

set_option autoImplicit false

namespace Cslib.FiniteMultitapeComputationsWanted

@[nolint docBlame]
structure Action (extraStates extraTapes extraSymbols : ℕ) where
  state : Fin (extraStates + 1)
  write : Fin (extraTapes + 1) → Fin (extraSymbols + 3)
  move : Fin (extraTapes + 1) → {z : ℤ // z = -1 ∨ z = 0 ∨ z = 1}

@[nolint docBlame]
structure Machine where
  extraStates : ℕ
  extraTapes : ℕ
  extraSymbols : ℕ
  transition : Fin (extraStates + 1) → (Fin (extraTapes + 1) → Fin (extraSymbols + 3)) →
    Option (Action extraStates extraTapes extraSymbols)

@[nolint docBlame]
structure Configuration (M : Machine) where
  state : Fin (M.extraStates + 1)
  head : Fin (M.extraTapes + 1) → ℤ
  tape : Fin (M.extraTapes + 1) → ℤ → Fin (M.extraSymbols + 3)

@[expose, nolint docBlame]
def wordTape (extraSymbols : ℕ) (w : List Bool) (z : ℤ) : Fin (extraSymbols + 3) :=
  if 0 ≤ z then
    match w[z.toNat]? with
    | none => 0
    | some false => 1
    | some true => 2
  else 0

@[nolint docBlame]
structure ComputationModel where
  initial : (M : Machine) → List Bool → Configuration M
  halted : (M : Machine) → Configuration M → Prop
  step : (M : Machine) → Configuration M → Configuration M
  run : (M : Machine) → List Bool → ℕ → Configuration M
  outputAt : Machine → List Bool → List Bool → ℕ → Prop
  inEXPTIME : Language Bool → Prop
  polytimeManyOne : Language Bool → Language Bool → Prop
  EXPTIMEComplete : Language Bool → Prop

attribute [nolint docBlame] Action.state Action.write Action.move Machine.extraStates
  Machine.extraTapes Machine.extraSymbols Machine.transition Configuration.state Configuration.head
  Configuration.tape ComputationModel.initial ComputationModel.halted ComputationModel.step
  ComputationModel.run ComputationModel.outputAt ComputationModel.inEXPTIME
  ComputationModel.polytimeManyOne ComputationModel.EXPTIMEComplete

-- The model, one field at a time.

private def initialOf (M : Machine) (w : List Bool) : Configuration M :=
  { state := 0
    head := fun _ => 0
    tape := fun i z => if i = 0 then wordTape M.extraSymbols w z else 0 }

private def haltedOf (M : Machine) (c : Configuration M) : Prop :=
  M.transition c.state (fun i => c.tape i (c.head i)) = none

private def stepOf (M : Machine) (c : Configuration M) : Configuration M :=
  match M.transition c.state (fun i => c.tape i (c.head i)) with
  | none => c
  | some a =>
    { state := a.state
      head := fun i => c.head i + (a.move i).val
      tape := fun i z => if z = c.head i then a.write i else c.tape i z }

private def runOf (M : Machine) (w : List Bool) : ℕ → Configuration M
  | 0 => initialOf M w
  | t + 1 => stepOf M (runOf M w t)

private def outputOf (M : Machine) (w v : List Bool) (t : ℕ) : Prop :=
  haltedOf M (runOf M w t) ∧ ∀ z : ℤ, (runOf M w t).tape 0 z = wordTape M.extraSymbols v z

private def expTimeOf (L : Language Bool) : Prop :=
  ∃ (M : Machine) (c d : ℕ), ∀ w : List Bool,
    ∃ t ≤ 2 ^ (c * (w.length + 1) ^ d), ∃ b : Bool, outputOf M w [b] t ∧ (b = true ↔ w ∈ L)

private def reductionOf (L K : Language Bool) : Prop :=
  ∃ (M : Machine) (c d : ℕ), ∀ w : List Bool,
    ∃ t ≤ c * (w.length + 1) ^ d, ∃ v : List Bool, outputOf M w v t ∧ (w ∈ L ↔ v ∈ K)

private def model : ComputationModel where
  initial := initialOf
  halted := haltedOf
  step := stepOf
  run := runOf
  outputAt := outputOf
  inEXPTIME := expTimeOf
  polytimeManyOne := reductionOf
  EXPTIMEComplete K := expTimeOf K ∧ ∀ L : Language Bool, expTimeOf L → reductionOf L K

/-- **Finite multitape computations with full-tape binary output.** The specified model has
`extraStates + 1` states, `extraTapes + 1` two-sided integer-indexed tapes, and an alphabet
`Fin (extraSymbols + 3)`, with `0` blank, `1` false and `2` true. Initially the state and all
heads are `0`; tape zero contains the input word from position `0`, with blanks elsewhere,
and every other tape is blank. The transition reads the state and all scanned symbols;
its optional action simultaneously changes state, writes at every old head position and
moves each head independently by `-1`, `0` or `1`. Absence of an action means already halted,
with no extra transition charged, and leaves the configuration fixed. Runs start at the
initial configuration and apply one step per successor time.

Output at time `t` means that the run is halted and the entire tape zero equals `wordTape`
of the output word, including blanks outside the word. No final head positions or contents
of other tapes are prescribed. A language is in exponential time exactly when some machine
and natural constants `c, d` output its one-bit membership answer on every input `w` within
`2 ^ (c * (w.length + 1) ^ d)` steps. A polynomial-time many-one reduction uses its own
machine and natural constants to output a binary word within `c * (w.length + 1) ^ d`
steps, preserving membership in both directions on every input. Exponential-time completeness
means membership in this class and such a reduction from every language in the class.

Source: [the underlying machine, exact output and complexity predicates]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L9-L77). -/
@[nolint defsWithUnderscore]
def finite_multitape_computations :
    {S : ComputationModel //
      (∀ (M : Machine) (w : List Bool), S.initial M w =
        { state := 0
          head := fun _ => 0
          tape := fun i z => if i = 0 then wordTape M.extraSymbols w z else 0 }) ∧
      (∀ (M : Machine) (c : Configuration M),
        S.halted M c ↔ M.transition c.state (fun i => c.tape i (c.head i)) = none) ∧
      (∀ (M : Machine) (c : Configuration M), S.step M c =
        match M.transition c.state (fun i => c.tape i (c.head i)) with
        | none => c
        | some a =>
          { state := a.state
            head := fun i => c.head i + (a.move i).val
            tape := fun i z => if z = c.head i then a.write i else c.tape i z }) ∧
      (∀ (M : Machine) (w : List Bool), S.run M w 0 = S.initial M w) ∧
      (∀ (M : Machine) (w : List Bool) (t : ℕ),
        S.run M w (t + 1) = S.step M (S.run M w t)) ∧
      (∀ (M : Machine) (w v : List Bool) (t : ℕ),
        S.outputAt M w v t ↔ S.halted M (S.run M w t) ∧
          ∀ z : ℤ, (S.run M w t).tape 0 z = wordTape M.extraSymbols v z) ∧
      (∀ L : Language Bool, S.inEXPTIME L ↔
        ∃ (M : Machine) (c d : ℕ), ∀ w : List Bool,
          ∃ t ≤ 2 ^ (c * (w.length + 1) ^ d), ∃ b : Bool,
            S.outputAt M w [b] t ∧ (b = true ↔ w ∈ L)) ∧
      (∀ L K : Language Bool, S.polytimeManyOne L K ↔
        ∃ (M : Machine) (c d : ℕ), ∀ w : List Bool,
          ∃ t ≤ c * (w.length + 1) ^ d, ∃ v : List Bool,
            S.outputAt M w v t ∧ (w ∈ L ↔ v ∈ K)) ∧
      (∀ K : Language Bool, S.EXPTIMEComplete K ↔
        S.inEXPTIME K ∧ ∀ L : Language Bool, S.inEXPTIME L → S.polytimeManyOne L K)} :=
  ⟨model, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

end Cslib.FiniteMultitapeComputationsWanted
