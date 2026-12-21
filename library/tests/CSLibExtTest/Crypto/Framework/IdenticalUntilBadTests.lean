/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.IdenticalUntilBad

/-!
# Tests for stateful oracle handlers that are identical until bad

For Boolean states, `true` is bad. A `true` query raises the bad flag in the two
sticky handlers. The handlers agree on good-to-good transitions but give different
answers on entering a bad state and on starting from one. Changing an answer on a
good-to-good transition or clearing the bad flag violates the condition.
The last example runs an oracle program against a handler with point-mass coins,
which is running it on that coin.
-/

namespace Cslib.Crypto.FrameworkTests.IdenticalUntilBad

open Cslib.Crypto.Framework.LazySampling

private def badStates : Set Bool := {true}

private noncomputable def leftHandler (s q : Bool) : PMF (Bool × Bool) :=
  PMF.pure (false, s || q)

private noncomputable def rightHandler (s q : Bool) : PMF (Bool × Bool) :=
  PMF.pure (s || q, s || q)

private noncomputable def wrongAnswer (s q : Bool) : PMF (Bool × Bool) :=
  PMF.pure (true, s || q)

private noncomputable def resetFlag (_ q : Bool) : PMF (Bool × Bool) :=
  PMF.pure (false, q)

-- Compute both defining conditions on the concrete fixtures without the predicate.
private theorem agree_on_good :
    ∀ s ∉ badStates, ∀ q a t, t ∉ badStates →
      leftHandler s q (a, t) = rightHandler s q (a, t) := by
  intro s hs q a t ht
  cases s <;> cases q <;> cases a <;> cases t <;>
    simp_all [badStates, leftHandler, rightHandler, PMF.pure_apply]

private theorem sticky_support :
    ∀ s ∈ badStates, ∀ q,
      (leftHandler s q).support ⊆ Prod.snd ⁻¹' badStates ∧
        (rightHandler s q).support ⊆ Prod.snd ⁻¹' badStates := by
  intro s hs q
  cases s <;> cases q <;> simp_all [badStates, leftHandler, rightHandler]

example : IdenticalUntilBad badStates leftHandler rightHandler :=
  identicalUntilBad_iff_support_subset.mpr ⟨agree_on_good, sticky_support⟩

-- The answer can differ both when the flag is raised and after it has been set.
example : leftHandler false true (false, true) = 1 ∧ rightHandler false true (false, true) = 0 := by
  simp [leftHandler, rightHandler, PMF.pure_apply]

example : leftHandler true false (false, true) = 1 ∧ rightHandler true false (false, true) = 0 := by
  simp [leftHandler, rightHandler, PMF.pure_apply]

private theorem good_disagreement :
    leftHandler false false (false, false) ≠ wrongAnswer false false (false, false) := by
  simp [leftHandler, wrongAnswer, PMF.pure_apply]

example : ¬ IdenticalUntilBad badStates leftHandler wrongAnswer := by
  intro h
  exact good_disagreement ((identicalUntilBad_iff_support_subset.mp h).1
    false (by simp [badStates]) false false false (by simp [badStates]))

private theorem resetFlag_exits_bad : (false, false) ∈ (resetFlag true false).support := by
  simp [resetFlag]

-- A bad-to-good step is disallowed for either handler, even when the good steps agree.
example : (¬ IdenticalUntilBad badStates leftHandler resetFlag) ∧
    (¬ IdenticalUntilBad badStates resetFlag leftHandler) := by
  have hbad : true ∈ badStates := by simp [badStates]
  constructor
  · intro h
    have hnext :=
      ((identicalUntilBad_iff_support_subset.mp h).2 true hbad false).2 resetFlag_exits_bad
    simp [badStates] at hnext
  · intro h
    have hnext :=
      ((identicalUntilBad_iff_support_subset.mp h).2 true hbad false).1 resetFlag_exits_bad
    simp [badStates] at hnext

-- An empty bad set leaves only agreement; a full bad set makes both clauses vacuous.
example : IdenticalUntilBad (∅ : Set Bool) leftHandler leftHandler := by
  apply identicalUntilBad_iff_support_subset.mpr
  simp

example : IdenticalUntilBad (Set.univ : Set Bool) leftHandler resetFlag := by
  apply identicalUntilBad_iff_support_subset.mpr
  constructor
  · intro s hs
    exact (hs (Set.mem_univ s)).elim
  · intro s _ q
    rw [Set.preimage_univ]
    exact ⟨Set.subset_univ _, Set.subset_univ _⟩

example {σ X Y α R : Type*} (H : σ → X → PMF (Y × σ)) (r : R)
    (A : R → Cslib.Crypto.Framework.OracleComp X Y α) (σ0 : σ) :
    Cslib.Crypto.Framework.runCoinsStateful H (PMF.pure r) A σ0 = runState H (A r) σ0 := by
  simp [Cslib.Crypto.Framework.runCoinsStateful]

end Cslib.Crypto.FrameworkTests.IdenticalUntilBad
