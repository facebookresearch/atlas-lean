/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FixedLengthErasureDistortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open scoped BigOperators
open InformationTheory

-- Send the first source bit and select the second stored coordinate using that bit.
-- This optimal code does NOT always erase the same position.
private def enc (x : Fin 3 → Bool) : Fin 2 → Bool :=
  ![x 0, if x 0 then x 1 else x 2]

private def dec (m : Fin 2 → Bool) : Fin 3 → Option Bool :=
  if m 0 then ![some true, some (m 1), none] else ![some false, none, some (m 1)]

example :
    (∑ x : Fin 3 → Bool, (Finset.univ.filter fun i => dec (enc x) i = none).card) = 8 := by
  have hv : ∀ x i, dec (enc x) i = none ∨ dec (enc x) i = some (x i) := by
    decide +kernel
  have cells : ∀ m : Fin 2 → Bool,
      (Finset.univ.filter fun i => dec m i = none).card = 1 ∧
      (Finset.univ.filter fun x => enc x = m).card = 2 := by
    decide +kernel
  exact ((fixed_length_erasure_distortion 2 1).2 enc dec hv).2.mpr cells

-- At length three with just one stored bit, any valid code with an
-- underused message pays strictly more than two erasures on average per source word.
example (f : (Fin 3 → Bool) → Fin 1 → Bool)
    (g : (Fin 1 → Bool) → Fin 3 → Option Bool)
    (hv : ∀ x i, g (f x) i = none ∨ g (f x) i = some (x i))
    (hsmall : ∃ m, (Finset.univ.filter fun x => f x = m).card < 4) :
    16 < ∑ x, (Finset.univ.filter fun i => g (f x) i = none).card := by
  obtain ⟨m, hm⟩ := hsmall
  obtain ⟨hl, he⟩ := (fixed_length_erasure_distortion 1 2).2 f g hv
  have hlow : 16 ≤ ∑ x, (Finset.univ.filter fun i => g (f x) i = none).card := hl
  apply lt_of_le_of_ne hlow
  intro h
  have hc := ((he.mp h.symm) m).2
  exact (Nat.ne_of_lt hm) (show _ = 4 from hc)
