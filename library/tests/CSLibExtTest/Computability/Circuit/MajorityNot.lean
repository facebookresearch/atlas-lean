/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.MajorityNot

/-! Tests of majority evaluation, synthesis without monotonicity, and both empty arities. -/

namespace Cslib.Circuits.MajorityNot

open MetaMathlibExt

-- Check the vote against its pairwise-intersection formula on all eight input triples.
example (a b c : Bool) :
    interpretation .maj (fun i => if i = 0 then a else if i = 1 then b else c) =
      ((a && b) || (b && c) || (c && a)) := by
  cases a <;> cases b <;> cases c <;> rfl

-- A self-dual target can decrease in its input and can mix different selected outputs.
example : ∃ c : Circuit signature 1 2,
    c.Computes interpretation (fun x j => if j = 0 then !(x 0) else x 0) := by
  apply (exists_computes_iff_selfDual _).2
  intro j
  funext x
  by_cases h : j = 0 <;> simp [booleanFunctionDual, booleanVectorComplement, h]

-- AND is not constant, but it too violates the symmetry: test a mixed input and its complement.
example : ¬ ∃ c : Circuit signature 2 1,
    c.Computes interpretation (single fun x => x 0 && x 1) := by
  intro h
  have bad := congrFun ((exists_computes_iff_selfDual _).1 h 0) (fun i => decide (i = 0))
  contradiction

-- No gate or wire can supply an output when there is no possible first input.
example : IsEmpty (Circuit signature 0 2) := by
  let project : Interpretation signature (Fin 0) := fun op x => match op with
    | .neg => x 0
    | .maj => x 0
  exact ⟨fun c => Fin.elim0 (c.eval project id 1)⟩

example : Nonempty (Circuit signature 0 0) := ⟨Circuit.id signature 0⟩

-- With a high bit, even distinct outputs of a closed circuit are possible.
example : ∃ c : Circuit withOne 0 2,
    c.Computes withOneInterpretation (fun _ j => decide (j = 1)) := exists_computes_withOne _

end Cslib.Circuits.MajorityNot
