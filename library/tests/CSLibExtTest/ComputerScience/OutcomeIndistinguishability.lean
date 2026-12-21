/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.OutcomeIndistinguishability

/-!
# Tests for outcome indistinguishability

* The defining law of `outcomeIndistinguishability`.
* Every predictor is outcome indistinguishable for the empty class of distinguishers.
* A no-access distinguisher that ignores its batch has acceptance gap `0`, so every predictor is
  outcome indistinguishable for the class made of it alone.
-/

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability.Tests

variable {X : Type*} [Fintype X] (D : PMF (X × Bool)) (p : X → unitInterval) (k n : ℕ)
  (interpret : (Fin k → Bool) → X → unitInterval) (code : Fin k → Bool)
  (hcode : interpret code = p)

example (access : Access) (𝒜 : Set (Distinguisher X k n access)) (ε : { ε : ℝ // 0 < ε }) :
    (outcomeIndistinguishability D p k n interpret code hcode access).1 𝒜 ε ↔ ∀ A ∈ 𝒜,
      |acceptanceProbability (D.iidTuple n) (runDistinguisher p code access A) -
        acceptanceProbability ((simulatedLaw D p).iidTuple n)
          (runDistinguisher p code access A)| ≤ (ε : ℝ) :=
  (outcomeIndistinguishability D p k n interpret code hcode access).2 𝒜 ε

example (access : Access) (ε : { ε : ℝ // 0 < ε }) :
    (outcomeIndistinguishability D p k n interpret code hcode access).1 ∅ ε :=
  fun _ h => absurd h (Set.notMem_empty _)

example (q : PMF Bool) (ε : { ε : ℝ // 0 < ε }) :
    (outcomeIndistinguishability D p k n interpret code hcode .noAccess).1
      ({fun _ => q} : Set (Batch X n → PMF Bool)) ε := by
  intro A hA
  have hA' : A = fun _ => q := hA
  subst hA'
  have h : runDistinguisher p code .noAccess (fun _ => q : Batch X n → PMF Bool) = fun _ => q := by
    funext z
    rfl
  simp only [acceptanceProbability, h, PMF.bind_const, sub_self, abs_zero]
  exact ε.2.le

end Cslib.Crypto.OutcomeIndistinguishability.Tests
