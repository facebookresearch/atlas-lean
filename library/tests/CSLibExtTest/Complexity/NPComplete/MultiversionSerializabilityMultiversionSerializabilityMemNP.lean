/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiversionSerializabilityMultiversionSerializabilityMemNP

/-!
# Tests for multiversion serializability certificates
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MultiversionSerializabilityMultiversionSerializabilityMemNP

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
open MetaMathlibExt.BitstringEncoding

private abbrev instanceWithInactiveTransactions : MultiversionSerializabilityInstance :=
  (8, [(0, 0, true), (6, 0, true), (5, 0, false), (5, 1, true)])

private theorem accepts :
    multiversionSerializabilityDec (bitEncode instanceWithInactiveTransactions) = true := by
  let i := instanceWithInactiveTransactions
  let π : List ℕ := [0, 5, 6, 1, 2, 3, 4, 7]
  let V : ℕ → Option ℕ := fun j => if j = 2 then some 0 else none
  have hπ : π.Perm (List.range i.1) := by decide
  have hw : WellFormed i := by unfold WellFormed; decide
  have hs : serial i.2 π = [(0, 0, true), (5, 0, false), (5, 1, true), (6, 0, true)] := rfl
  have hV : IsInterpretation i.2 V := by
    intro p hp hr q hq
    have hp' : p < 4 := hp
    have casesP : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases casesP with rfl | rfl | rfl | rfl
    · change true = false at hr
      cases hr
    · change true = false at hr
      cases hr
    · change some 0 = some q at hq
      obtain rfl := Option.some.inj hq
      exact ⟨by decide, rfl, rfl⟩
    · change true = false at hr
      cases hr
  have hfeas : MultiversionSerializabilityFeasible i := by
    refine ⟨V, hV, π, hπ, fun x => ?_⟩
    rw [hs]
    by_cases h₀ : x = 0
    · subst x
      rfl
    by_cases h₁ : x = 1
    · subst x
      rfl
    have hrange : List.range 4 = [0, 1, 2, 3] := rfl
    simp [i, finalValue, action, hrange, Ne.symm h₀, Ne.symm h₁]
  change multiversionSerializabilityDec (bitEncode i) = true
  simp [multiversionSerializabilityDec, hw, hfeas]

/-- A read that uses the first of two earlier writes can be certified even with
inactive transactions. The certificate satisfies the NP verifier's polynomial bound. -/
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode instanceWithInactiveTransactions).length ∧
        R (bitEncode instanceWithInactiveTransactions, w) = true := by
  obtain ⟨p, R, hR, h⟩ := multiversionSerializability_mem_NP
  exact ⟨p, R, hR, (h _).mp accepts⟩

private abbrev malformed : MultiversionSerializabilityInstance := (1, [(1, 0, true)])

/-- The NP verifier cannot accept a schedule with an out-of-range transaction. -/
example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode malformed).length →
        R (bitEncode malformed, w) = false := by
  obtain ⟨p, R, hR, h⟩ := multiversionSerializability_mem_NP
  have hbad : ¬ WellFormed malformed := by
    intro hw
    have hf := hw (1, 0, true) (by simp)
    exact (Nat.lt_irrefl 1) hf
  have hdec : multiversionSerializabilityDec (bitEncode malformed) = false := by
    simp [multiversionSerializabilityDec, hbad]
  refine ⟨p, R, hR, fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro hRw
  have ha := (h _).mpr ⟨w, hw, hRw⟩
  simp [hdec] at ha

end MultiversionSerializabilityMultiversionSerializabilityMemNP
end CSLibExtTest.Complexity.NPComplete
