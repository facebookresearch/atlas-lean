/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.MassivelyParallelModel

/-! # A silent execution and a round that exceeds only the receiving limit -/

namespace Cslib.Algorithms.Lean.Parallel.MPC.Tests

open Filter Asymptotics

private def quiet {m s w : ℕ} : Round m s w where
  send _ _ _ := []
  update _ bank _ := bank

private abbrev single : Model where
  machines _ := 1
  localWords n := n
  bits n := Nat.log 2 n + 1

private def silent (n : ℕ) (u : Fin n → Word (single.bits n)) :
    Execution (single.machines n) (single.localWords n) (single.bits n) where
  rounds := 1
  op _ := quiet
  state _ _ := u
  next _ := rfl

-- Every input is placed in order in the one bank. The sole round transmits nothing.
example : IsMPC single (fun _ _ => quiet) silent := by
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · intro n hn
    exact ⟨hn, by simp [Model.globalWords], (Nat.lt_pow_succ_log_self (by decide) n).le⟩
  · refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast (word_bound hn).2
  · intro n
    refine ⟨⟨fun i => (0, i), fun _ _ h => congrArg Prod.snd h⟩, fun _ => ⟨fun _ => rfl, ?_⟩⟩
    intro i j h
    exact (h ⟨j, Prod.ext (Subsingleton.elim _ _) rfl⟩).elim
  · intro n _ u i
    exact ⟨rfl, by simp [bounded, mail, silent, quiet]⟩

private def fanIn : Round 3 1 1 where
  send i bank j := if i ≠ 0 ∧ j = 0 then [bank 0] else []
  update _ bank _ := bank

private def zeros : Fin 3 → Bank 1 1 := fun _ _ _ => false

-- Two distinct senders each send one word to machine zero. No one sends to itself.
example : (∀ i, mail fanIn zeros i i = []) ∧
    (∀ i, ∑ j, (mail fanIn zeros i j).length ≤ 1) ∧ ¬ bounded fanIn zeros 1 := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  exact absurd (h.2.2 0) (by decide)

end Cslib.Algorithms.Lean.Parallel.MPC.Tests
