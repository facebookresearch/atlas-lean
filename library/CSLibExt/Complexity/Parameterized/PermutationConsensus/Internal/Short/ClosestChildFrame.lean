/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildren
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

@[expose] public section

/-! # Framing a single short-search successor -/

namespace Cslib.Complexity.ClosestChildFrame

open Cslib.Complexity.Internal
open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools

set_option autoImplicit false

/- The completed moved row, persistent budget, reverse output, and three private tapes. -/
inductive K | moved | budget | acc | temp | inner | payload
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.moved, .budget, .acc, .temp, .inner, .payload]
  (by intro k; cases k <;> decide)

/- Copy the unary budget, frame the row, then frame the combined payload. -/
inductive Lab | copy | restore | inner | join | outer | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList [.copy, .restore, .inner, .join, .outer, .done]
  (by intro l; cases l <;> decide)

/- Emit the reversed outer child frame while preserving the budget. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .budget .temp some id .copy .restore
  | .restore => splitB .temp .budget .payload some id id .restore .inner
  | .inner => emitFrame .moved .inner some id .inner .join
  | .join => moveB .inner .payload some id .join .outer
  | .outer => emitFrame .payload .acc some id .outer .done
  | .done => .halt

/- Raw moved word, persistent unary budget, reverse accumulator and temporary frame stacks. -/
def st (w : List Bool) (r : ℕ) (a p q : List Bool) : K → List Bool
  | .moved => w
  | .budget => cnt true r
  | .acc => a
  | .temp => []
  | .inner => p
  | .payload => q

/- Clean child-framing call convention. -/
abbrev initial (w : List Bool) (r : ℕ) (a : List Bool) : K → List Bool := st w r a [] []

/- Emit exactly one double-framed child and clear the consumed moved word. The unary budget is
preserved and the older reverse accumulator is unchanged as a suffix. -/
theorem run (w : List Bool) (r : ℕ) (a : List Bool) (v : Bool) :
    ∃ v', RunLe prog (5 * w.length + 3 * r + 7) ⟨some .copy, v, initial w r a⟩
      ⟨some .done, v', initial [] r ((delimit (delimit w ++ cnt true r)).reverse ++ a)⟩ := by
  have h₁ := copy_run (M := prog) (a := K.budget) (b := K.payload) (t := K.temp)
    (first := .copy) (second := .restore) (next := .inner)
    rfl rfl (by decide) (by decide) (by decide) (initial w r a) v rfl
  have he₁ : update (initial w r a) .payload (cnt true r ++ []) = st w r a [] (cnt true r) := by
    funext k
    cases k <;> simp [st]
  change RunLe prog ((2 * (cnt true r).length) + 2) _
    ⟨some .inner, false, update (initial w r a) .payload (cnt true r ++ [])⟩ at h₁
  rw [he₁, List.length_replicate] at h₁
  have h₂ := StackFrames.emit_word (M := prog) (a := K.moved) (b := K.inner)
    (self := .inner) (next := .join) rfl (by decide) (st w r a [] (cnt true r)) false
  have he₂ : update (update (st w r a [] (cnt true r)) .moved []) .inner
      ((delimit w).reverse ++ []) = st [] r a (delimit w).reverse (cnt true r) := by
    funext k
    cases k <;> simp [st]
  change RunLe prog (w.length + 1) _
    ⟨some .join, false, update (update (st w r a [] (cnt true r)) .moved []) .inner
      ((delimit w).reverse ++ [])⟩ at h₂
  rw [he₂] at h₂
  obtain ⟨v', h₃⟩ := move_run (M := prog) (a := K.inner) (b := K.payload)
    (self := .join) (next := .outer) rfl (by decide)
    (st [] r a (delimit w).reverse (cnt true r)) false
  have he₃ : update (update (st [] r a (delimit w).reverse (cnt true r)) .inner [])
        .payload ((delimit w).reverse.reverse ++ cnt true r) =
      st [] r a [] (delimit w ++ cnt true r) := by
    funext k
    cases k <;> simp [st]
  change RunLe prog ((delimit w).reverse.length + 1) _
    ⟨some .outer, v', update (update (st [] r a (delimit w).reverse (cnt true r)) .inner [])
      .payload ((delimit w).reverse.reverse ++ cnt true r)⟩ at h₃
  rw [he₃, List.length_reverse, length_delimit] at h₃
  have h₄ := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .outer) (next := .done) rfl (by decide) (st [] r a [] (delimit w ++ cnt true r)) v'
  have he₄ : update (update (st [] r a [] (delimit w ++ cnt true r)) .payload []) .acc
      ((delimit (delimit w ++ cnt true r)).reverse ++ a) =
      initial [] r ((delimit (delimit w ++ cnt true r)).reverse ++ a) := by
    funext k
    cases k <;> rfl
  change RunLe prog ((delimit w ++ cnt true r).length + 1) _
    ⟨some .done, false, update (update (st [] r a [] (delimit w ++ cnt true r)) .payload []) .acc
      ((delimit (delimit w ++ cnt true r)).reverse ++ a)⟩ at h₄
  rw [he₄, List.length_append, length_delimit, List.length_replicate] at h₄
  exact ⟨false, (((h₁.trans h₂).trans h₃).trans h₄).mono (by omega)⟩

end Cslib.Complexity.ClosestChildFrame
