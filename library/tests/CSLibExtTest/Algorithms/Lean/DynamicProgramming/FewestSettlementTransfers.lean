/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers

/-! Direct matching uses fewer transfers than indiscriminate debtor–creditor cancellation. -/

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers.Tests

open Finset

private def b (x : Fin 5) : ℤ := [-3,-2,2,3,0].getD x.val 0
private def paired : List (Finset (Fin 5)) := [{0,3},{1,2}]
private def direct : List (Payment (Fin 5)) := [⟨0,3,3⟩,⟨1,2,2⟩]

-- In every settling script both originally negative accounts must make at least one payment. In
-- particular, one transfer cannot get both of their balances to zero.
private theorem run_one {t : Payment (Fin 5)} : ¬ ∀ x, run b [t] x = 0 := by
  intro h
  have needed (x : Fin 5) (negative : b x < 0) : x = t.payer := by
    by_contra ne; have hx := h x; simp only [run,Payment.post,ite_eq_right ne,add_zero] at hx
    split at hx <;> omega
  have a := needed 0 (by decide); have c := needed 1 (by decide)
  exact (by decide : (0 : Fin 5) ≠ 1) (a.trans c.symm)

example : IsLeast {k | ∃ p : List (Payment (Fin 5)), (∀ x, run b p x = 0) ∧ p.length = k} 2 := by
  refine ⟨⟨direct,by decide,rfl⟩,?_⟩; rintro _ ⟨p,finish,rfl⟩
  cases p with
  | nil => exact (by decide : b 0 ≠ 0) (finish 0) |>.elim
  | cons t rest => cases rest with
    | nil => exact (run_one finish).elim
    | cons _ _ => simp

private def check : IO Unit := do
  let some (blocks,p) := settle b | throw (IO.userError "balanced input rejected")
  unless blocks.toFinset == paired.toFinset && p.toFinset == direct.toFinset && p.length == 2 do
    throw (IO.userError "match the complementary pairs and omit the zero account")
  let greedy := discharge b [active b]
  unless greedy.length == 3 && (List.finRange 5).all (fun x => run b greedy x == 0) do
    throw (IO.userError "the single-block greedy script is feasible but not shortest")
  let b' (x : Fin 8) : ℤ := [-8,-7,-6,3,4,6,8,0].getD x.val 0
  let some (q,ts) := settle b' | throw (IO.userError "three-block input rejected")
  unless q.length == 3 && ts.length == 4 && (List.finRange 8).all (fun x => run b' ts x == 0) do
    throw (IO.userError "one optimum block has three participants")
  unless settle (fun _ : Fin 0 => (0 : ℤ)) == some ([],[]) &&
      settle (fun _ : Fin 4 => (0 : ℤ)) == some ([],[]) do throw (IO.userError "empty support")
  unless (settle (fun _ : Fin 2 => (3 : ℤ))).isNone do throw (IO.userError "nonzero total")

#eval check

end Cslib.Algorithms.Lean.FewestSettlementTransfers.Tests
