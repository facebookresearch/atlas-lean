/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleTracking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# One outcome tracking all untouched stars of a host
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **One positive-mass outcome avoiding a finite list of events.** Under the independent
proposal law, if each of $q$ bad events has mass at most $h$ and $qh<1$, one outcome
of positive mass avoids every event. Independence of the bad events is not required.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: union bound)][glockKuhnLoOsthus2023]. -/
public theorem avoid_proposal_events {m : ℕ} {J : Type*} [Fintype J] (p : Fin m → ℚ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (bad : J → (Fin m → Bool) → Prop)
    [∀ j, DecidablePred (bad j)] (cap : ℝ)
    (bound : ∀ j, (∑ b, if bad j b then (proposalMass p b : ℝ) else 0) ≤ cap)
    (budget : Fintype.card J * cap < 1) : ∃ b, 0 < proposalMass p b ∧ ∀ j, ¬bad j b := by
  classical
  have nn (b) : 0 ≤ proposalMass p b := by
    apply Finset.prod_nonneg; intro i _; split_ifs
    · exact (valid i).1
    · exact sub_nonneg.mpr (valid i).2
  have norm : (∑ b : Fin m → Bool, (proposalMass p b : ℝ)) = 1 := by
    exact_mod_cast (show (∑ b : Fin m → Bool, proposalMass p b) = 1 by
      simpa using proposal_prescription p ∅ ∅ (by simp))
  by_contra no
  have each (b) : (proposalMass p b : ℝ) ≤ ∑ j, if bad j b then (proposalMass p b : ℝ) else 0 := by
    have pos (j) : (0 : ℝ) ≤ (if bad j b then (proposalMass p b : ℝ) else 0) := by
      split_ifs; · exact_mod_cast nn b
      · exact le_rfl
    by_cases live : 0 < proposalMass p b
    · obtain ⟨j,hj⟩ : ∃ j, bad j b := by
        by_contra! all; exact no ⟨b,live,all⟩
      simpa only [ite_eq_left hj] using Finset.single_le_sum (fun j _ ↦ pos j) (Finset.mem_univ j)
    · exact (show (proposalMass p b : ℝ) ≤ 0 by exact_mod_cast le_of_not_gt live).trans
        (Finset.sum_nonneg fun j _ ↦ pos j)
  have sum := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ each b
  rw [norm, Finset.sum_comm] at sum
  have capAll := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ bound j
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at capAll
  exact budget.not_ge (sum.trans capAll)

end MathlibExt.Combinatorics.UniversalCycles
