/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FreeCoordinateExtraction
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Ternary extraction with and without enough free positions

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.4, Problem 6.11, pp. 208–209, asks about binary output. These
small ternary-to-ternary rank calculations are diagnostics of the linear criterion here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.FreeCoordinateExtraction MathlibExt.Probability.MarkovMixing
open Finset Module

namespace FreeCoordinateExtractionTest

/-- **Two free symbols suffice, one does not.** Take the three columns $(1,i)$ for the three
ternary field elements. Any two free positions give two uniform ternary symbols. With only the
first position free and shift $(1,1)$, the output is uniform on the three points whose second
coordinate is one; its TV from the uniform law on nine points is exactly $2/3$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.4, Problem 6.11, pp. 208–209, concerns a ternary source and an
approximate binary extractor. The exact two-coordinate threshold below is a different example. -/
theorem three_labels :
    let a : Fin 3 ↪ ZMod 3 := Function.Embedding.refl _
    let A := fun i (j : Fin 2) ↦ a i ^ (j : ℕ)
    let p := mass A {0} (fun _ ↦ 1)
    (∀ S : Finset (Fin 3), 2 ≤ S.card → ∀ b y, mass A S b y = 1/9) ∧
      (∀ y, p y = if y 1 = 1 then 1/3 else 0) ∧ tvDist p (fun _ ↦ 1/9) = 2/3 := by
  intro a A p
  have H (y : Fin 2 → ZMod 3) : #{u : ({0} : Finset (Fin 3)) → ZMod 3 |
      (fun _ ↦ 1) + columns A {0} u = y} = if y 1 = 1 then 1 else 0 := by
    dsimp only [A,a]; decide +revert +kernel
  have hp (y : Fin 2 → ZMod 3) : p y = if y 1 = 1 then 1/3 else 0 := by
    simp only [p, mass, H]; split_ifs <;> norm_num
  refine ⟨fun S hs b y ↦ ?_, hp, ?_⟩
  · have eqv := (vandermonde a S hs).2 b y
    norm_num [ZMod.card] at eqv; exact eqv
  · have ht : (univ.filter fun y : Fin 2 → ZMod 3 ↦ y 1 = 1).card = 3 := by decide
    have hc : (univ.filter fun y : Fin 2 → ZMod 3 ↦ y 1 ≠ 1).card = 6 := by decide
    have absEq (y : Fin 2 → ZMod 3) : |p y - 1/9| =
        (if y 1 = 1 then 2/9 else 0) + (if y 1 ≠ 1 then 1/9 else 0) := by
      rw [hp]; by_cases h : y 1 = 1 <;> norm_num [h]
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [absEq]; rw [sum_add_distrib]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, ht, hc]; norm_num

/-- **An output check can vanish on every input column.** Duplicating a scalar into two
outputs misses $(0,1)$ even with every input free. The difference of the output coordinates
is a genuine nonzero check even though its pullback is the zero word.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.4, Problem 6.11, pp. 208–209, asks about approximate extraction.
This check is a finite diagnostic of the dual formulation, not part of the source problem. -/
theorem duplicate :
    let A := fun (_ : Fin 3) (_ : Fin 2) ↦ (1 : ZMod 3)
    let φ : Module.Dual (ZMod 3) (Fin 2 → ZMod 3) :=
      LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) 0 - LinearMap.proj 1
    φ ≠ 0 ∧ (∀ i, φ (A i) = 0) ∧ ¬Function.Surjective (columns A univ) := by
  intro A φ
  have hn : φ ≠ 0 := by
    intro hz; have h := LinearMap.congr_fun hz (Pi.single 0 1)
    simp [φ] at h
  refine ⟨hn, fun _ ↦ by simp [A,φ], ?_⟩
  intro hs; obtain ⟨x,hx⟩ := hs (Pi.single 1 1)
  have h := congrArg φ hx
  simp [columns, LinearMap.sum_apply, A, φ] at h

end FreeCoordinateExtractionTest
