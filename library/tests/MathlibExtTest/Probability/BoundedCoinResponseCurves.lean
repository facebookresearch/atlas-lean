/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BoundedCoinResponseCurves
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quadratic that needs three unknown-bias flips

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.1.1, pp. 167–168, supplies the iid source context. The sharp
sample-cap separation here is a different, bias-dependent output problem.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace BoundedCoinResponseCurvesTest

open MathlibExt.Probability.BoundedCoinResponseCurves Finset

/-- **Degree is not the smallest sample cap.** Three flips suffice for $3p(1-p)$: accept
all three weight-one and all three weight-two words. Two flips do not suffice, even with
independent arbitrary auxiliary randomness: the unique middle coefficient would be $3/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Definition 6.1, p. 168, concerns one deterministic map for a class.
This finite example uses no abstention and targets a nonconstant polynomial in the bias. -/
theorem quadratic :
    let f := fun p : ℝ ↦ 3*p*(1-p)
    (∃ d : Finset ℕ → Bool, Set.EqOn f (response 3 (fun s ↦ if d s then 1 else 0)) (Set.Icc 0 1)) ∧
      ¬∃ h : Finset ℕ → ℝ, (∀ s ⊆ range 2, h s ∈ Set.Icc 0 1) ∧ Set.EqOn f (response 2 h)
        (Set.Icc 0 1) := by
  intro f; constructor
  · rw [deterministic]; let k j := if j = 1 ∨ j = 2 then 3 else 0
    refine ⟨k,?_,?_⟩
    · intro j hj; interval_cases j <;> decide
    · intro p _; norm_num [curve,wordMass,k,f,sum_range_succ,Nat.choose]; ring
  · rw [randomized]; rintro ⟨c,hc,he⟩
    let d := fun j : ℕ ↦ if j = 1 then (3/2 : ℝ) else 0
    have H : Set.EqOn (curve 2 c) (curve 2 d) (Set.Ioo 0 1) := by
      intro p hp; rw [← he ⟨hp.1.le,hp.2.le⟩]; norm_num [curve,wordMass,d,f,sum_range_succ]; ring
    have h := unique 2 c d H 1 (by decide); have hle := (hc 1 (by decide)).2
    norm_num [d] at h; linarith

end BoundedCoinResponseCurvesTest
