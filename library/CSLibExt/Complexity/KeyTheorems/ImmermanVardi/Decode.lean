/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Decode.Run
public import CSLibExt.Computability.Complexity.Host

/-!
# Immerman-Vardi: decoding an ordered graph into its unary layout

`layoutOf` decodes a bitstring as an ordered graph `(n, t)` and, when the edge table has length
exactly `n * n`, outputs the unary layout `1^n 0 t`; otherwise it outputs the empty bitstring.
It is defined in `ImmermanVardi/Decode/Spec.lean`, so that the machine files can state what they
compute. It is computable in polynomial time: the multi-stack machine `LayoutDecoder.prog`
computes it within `30 (|x| + 1)²` steps (`LayoutDecoder.run`), and the reduction host
`Cslib.Complexity.Host.isPolyTime_reduction` turns it into a polynomial-time machine for the
canonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.ComplexityTheory

/-- **The layout decoder as a host component.** The component machine whose stacks, stack
alphabets, labels and program are those of the multi-stack machine that computes the unary
layout, with its eleven stacks listed once each: the input, the output, the number block, the
edge table, the counter of the table length, the counter of the value, the two scratch stacks,
the copy of the value, the loop index and the counter of the square. -/
abbrev layoutComp : Cslib.Complexity.Host.Comp where
  K := LayoutDecoder.K
  Γ := LayoutDecoder.Γ
  L := LayoutDecoder.Lab
  prog := LayoutDecoder.prog
  ks := [.X, .O, .R, .T, .Mc, .V, .W1, .W2, .N2, .Ad, .P]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

theorem isPolyTime_layoutOf : IsPolyTime layoutOf :=
  Cslib.Complexity.Host.isPolyTime_reduction (c := layoutComp) (cX := LayoutDecoder.K.X)
    (cO := LayoutDecoder.K.O) (gX := id) (start := LayoutDecoder.Lab.blk)
    (done := LayoutDecoder.Lab.done) (Equiv.refl Bool) layoutOf
    (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) rfl fun x => by
      obtain ⟨v, S, r, h⟩ := LayoutDecoder.run x
      rw [List.map_id]
      exact ⟨v, S, r.mono (le_of_eq (by simp)), by simpa using h⟩

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
