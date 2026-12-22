/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.BoundedModelChecking

/-! # Boundary cases for the existential LTL encoding -/

namespace Cslib.LTL.BoundedModelCheckingTests

open BoundedModelChecking Std.Tactic.BVDecide

private def init : BoolExpr (Fin 1) := .not (.literal 0)
private def toggle : BoolExpr (Fin 1 ⊕ Fin 1) := .gate .xor (.literal (.inl 0)) (.literal (.inr 0))
private def bit (_ : Unit) : BoolExpr (Fin 1) := .literal 0
private def lowHigh (p : ℕ × Fin 1) : Bool := p.1 == 1

-- At bound zero the toggle has no back edge. Neither polarity of next is witnessed,
-- nor is a global property established just by checking the first state.
example : (encode init toggle bit (.not (.atom ())) 0).eval lowHigh = true := by decide
example : (encode init toggle bit (.next (.atom ())) 0).eval lowHigh = false := by decide
example : (encode init toggle bit (.not (.next (.atom ()))) 0).eval lowHigh = false := by decide
example : (encode init toggle bit (.always (.not (.atom ()))) 0).eval lowHigh = false := by decide

-- The initial predicate and every unrolled step must be satisfied, even for truth.
example : (encode init toggle bit .top 0).eval (fun _ => true) = false := by decide
example : (encode init toggle bit .top 1).eval (fun _ => false) = false := by decide

-- The until witness is reached only after wrapping around from time one to zero.
example : ModelsAt (KripkeStructure.ofFormulas init toggle bit)
    (.next (.until (.atom ()) (.not (.atom ())))) 1 :=
  (sat_encode_iff init toggle bit _ 1).mp ⟨lowHigh, by unfold BoolExpr.Sat; decide⟩

-- Release requires its right operand even at the time of release.
example : (encode init toggle bit (.release (.atom ()) (.not (.atom ()))) 1).eval lowHigh =
    false := by decide

-- Both back edges exist, but only the self-loop at time one satisfies the second next.
example : (encode init (.const true) bit (.next (.next (.atom ()))) 1).eval lowHigh =
    true := by decide

-- The prefix (00, 00, 01) may repeat a state. Its last state requires a successor with
-- high bit set, so none of the three positions can be a loop entry.
example : (encode (.const true)
    (.gate .or (.not (.literal (.inl 0))) (.literal (.inr 1)))
    (fun _ : Unit => .literal (0 : Fin 2)) (.next (.next (.atom ()))) 2).eval
    (fun p => p.1 == 2 && p.2 == 0) = true := by decide

-- Even with no bits, the single state can close a loop at bound zero.
example : (encode (.const true) (.const true) (fun _ : Unit => .const true : Unit →
    BoolExpr (Fin 0)) (.always (.atom ())) 0).eval (fun _ => false) = true := by decide

end Cslib.LTL.BoundedModelCheckingTests
