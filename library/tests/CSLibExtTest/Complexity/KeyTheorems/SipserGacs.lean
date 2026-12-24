/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.SipserGacs
import CSLibExt.Computability.Complexity.BoolClosure

/-! # Tests for the Sipser-Gács-Lautemann theorem -/

open Cslib.Complexity Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.KeyTheorems.SipserGacs

private def startsWithTrue (x : List Bool) : Bool := x.headD false

private theorem startsWithTrue_mem_bpp : startsWithTrue ∈ BPP := by
  refine ⟨Polynomial.C 2, (fun q => q.1.headD false),
    isPolyTime_heads (fun _ a => a), fun x => ?_⟩
  cases hx : startsWithTrue x <;>
    simp [startsWithTrue] at hx <;> simp [hx]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List (List Bool) → Bool),
    IsPolyTime R ∧ AltQuant p.eval 2 true R [true, false] ∧
      ¬ AltQuant p.eval 2 true R [false, true] := by
  obtain ⟨p, R, hR, h⟩ := sipser_gacs_lautemann.1 startsWithTrue_mem_bpp
  exact ⟨p, R, hR, (h _).mp rfl, fun hr => Bool.noConfusion ((h _).mpr hr)⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List (List Bool) → Bool),
    IsPolyTime R ∧ AltQuant p.eval 2 false R [true, false] ∧
      ¬ AltQuant p.eval 2 false R [false, true] := by
  obtain ⟨p, R, hR, h⟩ := sipser_gacs_lautemann.2 startsWithTrue_mem_bpp
  exact ⟨p, R, hR, (h _).mp rfl, fun hr => Bool.noConfusion ((h _).mpr hr)⟩
