/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.IteratedEntropyHarvest
import Mathlib.Tactic.NormNum

/-! # Three rounds on the same bit, with and without fresh randomness -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace IteratedEntropyHarvestTest

open MathlibExt.InformationTheory.IteratedEntropyHarvest Finset

private abbrev W := fun _ : ℕ ↦ 1


/-- **Three fresh seeds versus three copies of one source.** Read the same Boolean input in
three rounds. XOR with a fresh fair bit each time gives every three-bit transcript mass $1/8$
for any normalized source. If all rounds simply output the input, each marginal is fair for
a fair source, but the transcript false-true-false has zero mass rather than $1/8$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.3.4, Lemma 6.38, p. 196; diagnostic here separates conditioning
on outputs from checking the marginals alone. -/
theorem three_masks (p : Bool → ℝ) (hs : p false + p true = 1) :
    let mask := fun (_ : ℕ) (x : Bool) (s : Fin 1 → Bool) (_ : Fin 1) ↦ x ^^ s 0
    let copy := fun (_ : ℕ) (x : Bool) (_ : Fin 1 → Bool) (_ : Fin 1) ↦ x
    (∀ y : Tape (fun _ ↦ 1) 3, mass (harvest (d := fun _ ↦ 1) mask 3) p y = 1/8) ∧
      mass (harvest (d := fun _ ↦ 1) copy 3) (fun _ ↦ 1/2)
        ((((),fun _ ↦ false),fun _ ↦ true),fun _ ↦ false) = 0 := by
  intro mask copy
  have h : ∀ x y, (univ.filter (fun t : Tape W 3 ↦ harvest (d := W) mask 3 x t = y)).card = 1 := by
    dsimp [mask]; decide +kernel
  have hc : Fintype.card (Tape W 3) = 8 := by decide +kernel
  constructor
  · intro y; simp only [mass_eq_sum, h, hc, Fintype.sum_bool]; push_cast; linarith
  · let y : Tape W 3 := ((((),fun _ ↦ false),fun _ ↦ true),fun _ ↦ false)
    have he : ∀ x, (univ.filter (fun t : Tape W 3 ↦ harvest (d := W) copy 3 x t = y)).card = 0 := by
      dsimp [y, copy]; decide +kernel
    change mass _ _ y = _; simp [mass_eq_sum, he]

end IteratedEntropyHarvestTest
