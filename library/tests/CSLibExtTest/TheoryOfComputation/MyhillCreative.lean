/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.MyhillCreative
import CSLibExt.Computability.Decidability.REComplete

/-!
# Tests for Myhill's characterization of creative sets

Exercises completeness of the halting set, undecidability consequences in both
completeness and productivity formulations, and a productive witness applied to a
nonempty singleton recursively enumerable set disjoint from the halting set.

Source: A. Miller, *Lecture notes in Recursion Theory*, University of
Wisconsin, 2008,
`https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf`, Section 14,
Definitions 14.1 and 14.2 and Theorem 14.3 (Myhill), and Section 11,
Theorem 11.1 (Myhill's isomorphism theorem).
-/

set_option autoImplicit false

namespace CSLibExtTest.TheoryOfComputation.MyhillCreative

open Cslib.Decidability Cslib.MyhillCreativeWanted Encodable Denumerable
open Nat.Partrec (Code)

private theorem halting_manyOne_complete : ManyOneComplete haltingSet := by
  have h := myhill_creative rePred_haltingSet
  exact h.2.2.mp (h.2.1.mp (oneOneEquiv_refl haltingSet))

private theorem complete_not_computable {C : ℕ → Prop} (h : ManyOneComplete C) :
    ¬ ComputablePred C := by
  have hm := myhill_creative h.1
  have he := hm.2.1.mpr (hm.2.2.mpr h)
  exact fun hc ↦ not_computablePred_haltingSet
    (ComputablePred.computable_of_oneOneReducible he.2 hc)

private theorem productive_not_computable {C : ℕ → Prop} (hC : REPred C)
    (hp : ∃ q : ℕ → ℕ, Computable q ∧ ∀ e,
      (∀ n, enumRE e n → ¬ C n) → ¬ C (q e) ∧ ¬ enumRE e (q e)) :
    ¬ ComputablePred C := by
  have he := (myhill_creative hC).1.mp hp
  exact fun hc ↦ not_computablePred_haltingSet
    (ComputablePred.computable_of_oneOneReducible he.2 hc)

private theorem productive_singleton : ∃ e z w : ℕ,
    enumRE e z ∧ ¬ haltingSet z ∧ ¬ haltingSet w ∧ ¬ enumRE e w := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.none : Partrec fun _ : ℕ ↦ (Part.none : Part ℕ)))
  let z := encode c
  have hz : ¬ haltingSet z := by simp [z, haltingSet, ofNat_encode, hc]
  have hsingleton : REPred fun n : ℕ ↦ n = z :=
    (Primrec.eq.comp Primrec.id (Primrec.const z)).computablePred.to_re
  obtain ⟨s, hs⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (hsingleton.map (Computable.const 0).to₂))
  have he : ∀ n, enumRE (encode s) n ↔ n = z := by
    intro n
    simp [enumRE, ofNat_encode, hs, Part.assert]
  obtain ⟨q, -, hp⟩ := (myhill_creative rePred_haltingSet).1.mpr (oneOneEquiv_refl haltingSet)
  have hdis : ∀ n, enumRE (encode s) n → ¬ haltingSet n :=
    fun n hn ↦ (he n).mp hn ▸ hz
  obtain ⟨hk, hw⟩ := hp (encode s) hdis
  exact ⟨encode s, z, q (encode s), (he z).mpr rfl, hz, hk, hw⟩

end CSLibExtTest.TheoryOfComputation.MyhillCreative
