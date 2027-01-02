/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.GeneralizedPolicyImprovement

/-!
# Tests for generalized policy improvement

* One policy, exact action values and `ε = 0`: the improved policy of policy iteration is greedy
  for the maximum, and the bound gives the policy improvement theorem, in value and action-value
  form.
* Two policies and `ε`-accurate estimates: some policy is within `2 ε / (1 - γ)` of both values.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.GeneralizedPolicyImprovement

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1 in
/-- The improved policy is greedy for the (one-element) maximum of the exact action values. -/
theorem improve_isGPI (π : S → A) (s : S) (a : A) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun (_ : Unit) => qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun (_ : Unit) =>
        qValue M γ (policyValue M γ hM hγ0 hγ1 π) s (improve hM hγ0 hγ1 π s)) := by
  simp only [Finset.univ_unique, Finset.sup'_singleton]
  rw [improve, qValue_greedy]
  exact Finset.le_sup' (qValue M γ (policyValue M γ hM hγ0 hγ1 π) s) (Finset.mem_univ a)

include hM hγ0 hγ1 in
example (π : S → A) :
    policyValue M γ hM hγ0 hγ1 π ≤ policyValue M γ hM hγ0 hγ1 (improve hM hγ0 hγ1 π) := by
  intro s
  have h := sup'_policyValue_le_policyValue_add_of_gpi hM hγ0 hγ1 (fun (_ : Unit) => π)
    (fun _ s a => qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a) (ε := 0) (fun _ _ _ => by simp)
    (improve hM hγ0 hγ1 π) (improve_isGPI hM hγ0 hγ1 π) s
  simpa using h

include hM hγ0 hγ1 in
example (π : S → A) (s : S) (a : A) :
    qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a ≤
      qValue M γ (policyValue M γ hM hγ0 hγ1 (improve hM hγ0 hγ1 π)) s a := by
  have h := sup'_qValue_le_qValue_add_of_gpi hM hγ0 hγ1 (fun (_ : Unit) => π)
    (fun _ s a => qValue M γ (policyValue M γ hM hγ0 hγ1 π) s a) (ε := 0) (fun _ _ _ => by simp)
    (improve hM hγ0 hγ1 π) (improve_isGPI hM hγ0 hγ1 π) s a
  simpa using h

include hM hγ0 hγ1 in
example (π : Bool → S → A) (Q : Bool → S → A → ℝ) {ε : ℝ}
    (hQ : ∀ i s a, |Q i s a - qValue M γ (policyValue M γ hM hγ0 hγ1 (π i)) s a| ≤ ε) :
    ∃ π' : S → A, ∀ i s,
      policyValue M γ hM hγ0 hγ1 (π i) s ≤ policyValue M γ hM hγ0 hγ1 π' s + 2 * ε / (1 - γ) := by
  obtain ⟨π', hπ'⟩ := exists_gpi Q
  refine ⟨π', fun i s => ?_⟩
  exact (Finset.le_sup' (fun j => policyValue M γ hM hγ0 hγ1 (π j) s) (Finset.mem_univ i)).trans
    (sup'_policyValue_le_policyValue_add_of_gpi hM hγ0 hγ1 π Q hQ π' hπ' s)

end CSLibExtTest.Algorithms.Lean.MDP.GeneralizedPolicyImprovement
