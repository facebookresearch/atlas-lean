/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.GeneratorPrefixHardness
import Mathlib.Tactic

/-! # Missing a heavy prefix versus missing a light prefix

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.1, p. 270. These concrete multiplicities, stopping
counts and distinguishing gaps are tests of the finite theorem, not examples from the exercise.
-/

open GeneratorPrefixHardness Finset Cslib.Circuits

private def gen (s : Fin 2 → Bool) : Fin 4 → Bool := ![s 0 && s 1, false, false, s 0]
private def heavy : Fin 3 → Bool := ![false, false, false]
private def light : Fin 3 → Bool := ![true, false, false]
private def absent : Fin 3 → Bool := ![false, true, false]

example : (support (by decide : 3 ≤ 4) gen).card = 2 ∧
    multiplicity (by decide) gen heavy = 3 ∧ multiplicity (by decide) gen light = 1 := by decide

-- Early hit, last hit, and complete rejection in the same four-seed search.
example : search (by decide) gen heavy = (some (fun _ => false), 1) ∧
    search (by decide) gen light = (some (fun _ => true), 4) ∧
    search (by decide) gen absent = (none, 4) := by decide

private def only (y : Fin 3 → Bool) (x : Fin 4 → Bool) : Bool :=
  decide (x ∘ Fin.castLE (by decide : 3 ≤ 4) = y)

-- Both candidate sets are wrong on one of eight prefixes, but missing the heavy prefix costs
-- 5/8 of distinguishing gap, whereas missing the light one costs only 1/8.
example : gap gen (only light) = 1 / 8 ∧ gap gen (only heavy) = 5 / 8 := by
  have hl : #{s | only light (gen s) = true} = 1 := by decide
  have hh : #{s | only heavy (gen s) = true} = 3 := by decide
  have hu : ∀ y : Fin 3 → Bool, #{x | only y x = true} = 2 := by decide
  norm_num [gap, hl, hh, hu]

example : gap gen (fun x => decide (x ∘ Fin.castLE (by decide : 3 ≤ 4) ∈
    support (by decide) gen)) = 3 / 4 := by
  rw [(exact_gap (by decide) gen).1]
  have hc : (support (by decide : 3 ≤ 4) gen).card = 2 := by decide
  norm_num [hc]

-- Adding one false positive instead rejects no seeds and costs exactly its uniform mass, 1/8.
example : gap gen (fun x => decide (x ∘ Fin.castLE (by decide : 3 ≤ 4) ∈
    ({heavy, light, absent} : Finset (Fin 3 → Bool)))) = 5 / 8 := by
  let T (x : Fin 4 → Bool) := decide (x ∘ Fin.castLE (by decide : 3 ≤ 4) ∈
    ({heavy, light, absent} : Finset (Fin 3 → Bool)))
  change gap gen T = _
  have hs : #{s | T (gen s) = true} = 4 := by decide
  have hu : #{x | T x = true} = 6 := by decide
  norm_num [gap, hs, hu]

-- A prefix-bit projection stays a zero-gate distinguisher on the longer word.
example {σ : Signature} (I : Interpretation σ Bool) :
    let C := Circuit.wiring σ (fun _ : Fin 1 => (0 : Fin 3))
    let D := C.mapInputs (Fin.castLE (by decide : 3 ≤ 4))
    D.size = 0 ∧ ∀ x, D.eval I x 0 = x 0 := by simp [Circuit.eval_mapInputs, Function.comp_def]
