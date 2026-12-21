/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ParityCheckLogOdds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Local binary check and variable messages

Two biased inputs have even-parity mass $7/12$. Changing the observed syndrome swaps the masses,
not the magnitude of the log odds. Other checks exercise an uninformative neighbor, a forced bit,
and the exclusion of the recipient at a variable node.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister supplies the even-parity update and the variable update excluding the recipient. The
test inputs, nonzero syndrome case and resulting numbers are evaluated here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace ParityCheckLogOddsTest

open MathlibExt.InformationTheory.ParityCheckLogOdds Finset Real

/-- **Two biased incoming messages.**
For the first of two binary neighbors use masses $(3/4,1/4)$; for the second use $(2/3,1/3)$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the even-parity product rule; the particular numerical input pair is a test
defined here. -/
noncomputable def incoming (i : Fin 2) (b : Bool) : ℝ :=
  if i = 0 then (if b then 1 / 4 else 3 / 4) else (if b then 1 / 3 else 2 / 3)

private lemma numbers (s : Bool) : check univ incoming s false = (if s then 5 / 12 else 7 / 12) ∧
    check univ incoming s true = (if s then 7 / 12 else 5 / 12) := by
  obtain ⟨hs, hd⟩ := mass_identities univ incoming s
  cases s <;> norm_num [Fin.prod_univ_two, incoming] at hs hd ⊢ <;> constructor <;> linarith

/-- **A nonzero syndrome reverses the log odds.**
With two independent incoming zero-probabilities $3/4$ and $2/3$ (and complementary one-masses),
the log odds for syndrome zero is $\ln(7/5)$, and for syndrome one it is $-\ln(7/5)$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the even-parity update. This finite example for a prescribed nonzero syndrome and
its sign comparison are proved here. -/
theorem signed_odds : logOdds (check univ incoming false) = log (7 / 5) ∧
    logOdds (check univ incoming true) = -log (7 / 5) := by
  constructor
  · rw [logOdds, (numbers false).1, (numbers false).2]; norm_num
  · rw [logOdds, (numbers true).1, (numbers true).2, ← Real.log_inv]; norm_num

-- A positive equal-mass neighbor sends zero log odds for either syndrome.
example (s : Bool) : logOdds (check ({0} : Finset (Fin 2)) (fun _ _ ↦ 2) s) = 0 := by
  rw [check_llr _ (singleton_nonempty _) _ _ (by intros; norm_num)]
  simp [logOdds]

-- An incoming bit forced to one supports only recipient zero under syndrome one.
example : let p := fun (_ : Unit) (b : Bool) ↦ if b then (1 : ℝ) else 0
    check {()} p true false = 1 ∧ check {()} p true true = 0 := by
  intro p
  obtain ⟨hs, hd⟩ := mass_identities {()} p true
  norm_num [p] at hs hd
  constructor <;> linarith

-- The recipient's pair is identically zero and must be ignored; the local odds are 3:1 and
-- the remaining check gives 2:1, hence the outgoing odds are 6:1.
example : let a := fun b : Bool ↦ if b then (1 : ℝ) else 3
    let m := fun (j : Bool) (b : Bool) ↦ if j then (if b then (1 : ℝ) else 2) else 0
    logOdds (variableMass univ false a m) = log 6 := by
  intro a m
  simp only [logOdds, variableMass, show (univ : Finset Bool).erase false = {true} by decide,
    prod_singleton]
  norm_num [a, m]

end ParityCheckLogOddsTest
