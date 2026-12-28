/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PairwiseSeedAtoms
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Ternary lines with an extra slope coordinate

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.5, p. 75, asks for family-size lower bounds. These
finite saturation and nonuniform duplicate-seed diagnostics are provided here.
-/

open Finset InformationTheory.PairwiseSeedAtoms

namespace MathlibExtTest.PairwiseSeedAtoms

/-- **Nine ternary rows, or eighteen unequally weighted seeds.** The nine affine rows on
four inputs meet in one position per pair. Splitting every seed into weights $1/27$ and
$2/27$ leaves the pair law unchanged, although the seed distribution is no longer uniform.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Construction 3.23, p. 65, indexes affine functions by two
field elements. The slope column, agreement count and biased split are checked here. -/
public theorem split_lines :
    let F := ZMod 3
    let H (s : F × F) (i : Option F) := i.elim s.1 (fun x ↦ s.1 * x + s.2)
    let p (s : (F × F) × Bool) : ℝ := if s.2 then 2 / 27 else 1 / 27
    (∀ x y, x ≠ y → agreements (H y) (H x) = 1) ∧ PairLaw p (fun s i ↦ H s.1 i) := by
  intro F H p
  have h : PairLaw (fun _ : F × F ↦ (1 / 9 : ℝ)) H := by
    convert (affine_saturation (ZMod 3)).1 using 1; norm_num [F, ZMod.card]
  constructor
  · intro x y hxy
    have he := (saturated h (by norm_num [F, ZMod.card, Fintype.card_prod])).2 x y
      (by norm_num) (by norm_num) hxy
    simp [F, ZMod.card] at he; omega
  · classical
    have hs (P : F × F → Prop) [DecidablePred P] : (∑ s, if P s.1 then p s else 0) =
        ∑ u, if P u then (1 / 9 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro u _
      by_cases hu : P u <;> norm_num [hu, p, Fintype.sum_bool]
    constructor
    · intro s; dsimp [p]; split_ifs <;> norm_num
    · simpa using (hs (fun _ ↦ True)).trans (by simpa using h.total)
    · intro i a; rw [hs (fun u ↦ H u i = a)]; exact h.marginal i a
    · intro i j hij a b; rw [hs (fun u ↦ H u i = a ∧ H u j = b)]; exact h.pair i j hij a b

end MathlibExtTest.PairwiseSeedAtoms
