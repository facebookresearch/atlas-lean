/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NAESignedDictator
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) (sg : ∀ x, f x=1 ∨ f x= -1) :
    let p := 𝔼 r : Fin 3 → Fin 3 × Bool,
      let v := fun j : Fin 3 => f (fun i => if (r i).1=j then !(r i).2 else (r i).2)
      if v 0=v 1 ∧ v 1=v 2 then (1:ℝ) else 0
    p=0 → (1:ℝ) ≤ ∑ S : Finset (Fin 3) with S.card=1, boolFourierCoeff 3 f S^2 := by
  obtain ⟨_,_,h⟩ := nae_signed_dictator
  intro p hp; have le := (h 3 (by decide) f sg).1
  change 1-9*p/2 ≤ _ at le; simpa only [hp,mul_zero,zero_div,sub_zero] using le
