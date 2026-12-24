/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.TimedIMP.QuantitativeHoare
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Regression tests for quantitative Hoare logic over timed integer-state IMP
-/

namespace Cslib.TimedIMP.QuantitativeHoare.Tests

-- Skip pays one unit: the prepotential `P + 1` covers the postpotential `P`.
example (P : Potential) : quantitativeHoareLogic.derivable (P + 1) .skip P :=
  quantitativeHoareLogic.rules.skip P

-- The assignment rule evaluates the right-hand side in the old state: for `x := x + 1` and the
-- postpotential `s ↦ max (s x) 0`, the prepotential is `s ↦ max (s x + 1) 0 + 1`.
example : quantitativeHoareLogic.derivable (fun s => ((s "x" + 1).toNat : WithTop ℕ) + 1)
    (.assign "x" (.add (.var "x") (.const 1))) (fun s => ((s "x").toNat : WithTop ℕ)) := by
  simpa using quantitativeHoareLogic.rules.assign (fun s => ((s "x").toNat : WithTop ℕ)) "x"
    (.add (.var "x") (.const 1))

-- Consequence enlarges the prepotential and shrinks the postpotential: from `{2 + 1} skip {2}`,
-- derive `{5} skip {1}`.
example : quantitativeHoareLogic.derivable (fun _ => 5) .skip (fun _ => 1) :=
  quantitativeHoareLogic.rules.consequence ((fun _ => 2) + 1) (fun _ => 5) (fun _ => 2) (fun _ => 1)
    .skip (quantitativeHoareLogic.rules.skip fun _ => 2)
    (fun _ => show (2 + 1 : WithTop ℕ) ≤ 5 by decide) (fun _ => show (1 : WithTop ℕ) ≤ 2 by decide)

-- A loop whose guard is false pays one unit for its test: `{1} while false do skip {0}`. The body
-- premise has the infinite prepotential `0 + ↑false`.
example : quantitativeHoareLogic.derivable 1 (.while (.truth false) .skip) 0 := by
  have body : quantitativeHoareLogic.derivable (0 + liftGuard (.truth false)) .skip (0 + 1) :=
    quantitativeHoareLogic.rules.consequence _ _ _ _ .skip
      (quantitativeHoareLogic.rules.skip (0 + 1)) (fun _ => by simp [liftGuard, liftPred]) le_rfl
  have post : liftGuard (.not (.truth false)) = 0 := funext fun _ => by simp [liftGuard, liftPred]
  simpa [post] using quantitativeHoareLogic.rules.whileLoop 0 (.truth false) .skip body

-- Leastness gives inversion: a derivable triple for `skip` pays at least one unit everywhere.
private theorem skip_pays {P Q : Potential} (h : quantitativeHoareLogic.derivable P .skip Q) :
    Q + 1 ≤ P := by
  refine quantitativeHoareLogic.least (fun P c Q => c = .skip → Q + 1 ≤ P)
    { skip := fun _ _ => le_rfl
      assign := fun _ _ _ hc => by cases hc
      seq := fun _ _ _ _ _ _ _ hc => by cases hc
      ite := fun _ _ _ _ _ _ _ hc => by cases hc
      whileLoop := fun _ _ _ _ hc => by cases hc
      consequence := fun _ _ _ _ _ hR hP hQ hc s =>
        (add_le_add_left (hQ s) 1).trans ((hR hc s).trans (hP s)) } P .skip Q h rfl

-- So `{0} skip {0}` is not derivable, consequence steps included.
example : ¬ quantitativeHoareLogic.derivable 0 .skip 0 := fun h => by
  simpa using skip_pays h (fun _ => 0)

-- Validity: skip runs in one unit, so `{1} skip {0}` is valid and `{0} skip {0}` is not.
example : quantitativeHoareLogic.valid (fun _ => 1) .skip 0 :=
  (quantitativeHoareLogic.valid_iff _ _ _).2 fun s _ => ⟨s, 1, .skip s, by simp⟩

example : ¬ quantitativeHoareLogic.valid 0 .skip 0 := by
  rw [quantitativeHoareLogic.valid_iff]
  intro h
  obtain ⟨t, p, run, hp⟩ := h (fun _ => 0) (by simp)
  cases run
  simp at hp

-- An infinite prepotential asks for nothing, even of a loop that never stops.
example (Q : Potential) :
    quantitativeHoareLogic.valid (fun _ => ⊤) (.while (.truth true) .skip) Q :=
  (quantitativeHoareLogic.valid_iff _ _ _).2 fun _ h => absurd h (lt_irrefl _)

end Cslib.TimedIMP.QuantitativeHoare.Tests
