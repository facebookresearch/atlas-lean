/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.FairReduction

/-!
# Tests for the reduction of fair LTL satisfaction to ordinary LTL implication

The reduction applied to the constructed semantics, the two halves of the bridge to ordinary
model checking, and the vacuous case of the assumption `G F false`, under which no path is fair.
-/

namespace CSLibExtTest.Logics.LTL.FairReductionTests

open Cslib Cslib.LTL Cslib.LTL.Fairness WantedExt.Logic.FairInitialPathsWanted

variable {State Label Atom : Type} (lts : LTS State Label) (initial : Set State)
  (labelling : State → Set Atom) (h : ∀ s, ¬ lts.IsTerminal s)

-- The reduction for the constructed semantics, with the assumption unfolded.
example (A : List (FairnessConstraint Atom)) (φ : Formula Atom) :
    (fair_initial_path_semantics lts initial labelling h).satisfiesFair A φ ↔
      ModelChecking.Models lts initial (fun s p => p ∈ labelling s)
        (Formula.imp
          ((fair_initial_path_semantics lts initial labelling h).assumptionFormula A) φ) :=
  satisfiesFair_iff_models_imp _ A φ

-- The run half of the bridge: initial paths are the runs of ordinary model checking.
example (w : ωSequence State) :
    (⇑w : ℕ → State) ∈ (fair_initial_path_semantics lts initial labelling h).initialPaths ↔
      ModelChecking.IsRun lts initial w :=
  mem_initialPaths_iff_isRun _ w

-- The formula half of the bridge: truth on a path is ω-word truth under label membership.
example (w : ωSequence State) (φ : Formula Atom) :
    (fair_initial_path_semantics lts initial labelling h).holds (⇑w) φ ↔
      Word.Satisfies (fun s p => p ∈ labelling s) w φ :=
  holds_iff_word_satisfies _ w φ

/-- No sequence satisfies the assumption `G F false`. -/
theorem not_holds_always_eventually_false
    (S : FairPathSemantics lts initial labelling) (run : ℕ → State) :
    ¬ S.holds run (S.assumptionFormula [.unconditional (.not .top)]) := by
  rw [S.holds_spec, S.assumptionFormula_spec, List.foldr_cons, List.foldr_nil,
    S.unconditional_spec, Satisfies.and_iff, Satisfies.always_iff]
  rintro ⟨hGF, -⟩
  obtain ⟨j, hj⟩ := Satisfies.eventually_iff.mp (hGF 0)
  exact hj trivial

-- Under `G F false` both sides of the reduction hold for every formula, even `false`.
example (S : FairPathSemantics lts initial labelling) :
    S.satisfiesFair [.unconditional (.not .top)] Formula.bot ∧
      ModelChecking.Models lts initial (fun s p => p ∈ labelling s)
        (Formula.imp (S.assumptionFormula [.unconditional (.not .top)]) Formula.bot) := by
  have hsat : S.satisfiesFair [.unconditional (.not .top)] Formula.bot :=
    satisfiesFair_of_forall_not_fair S _ (fun run _ hfair =>
      not_holds_always_eventually_false lts initial labelling S run
        ((S.fairPaths_spec _ run).mp hfair).2) _
  exact ⟨hsat, (satisfiesFair_iff_models_imp S _ _).mp hsat⟩

-- With the empty assumption, fair satisfaction is ordinary satisfaction of `true → φ`.
example (S : FairPathSemantics lts initial labelling) (φ : Formula Atom) :
    S.satisfiesFair [] φ ↔
      ModelChecking.Models lts initial (fun s p => p ∈ labelling s)
        (Formula.imp Formula.top φ) := by
  rw [satisfiesFair_iff_models_imp, S.assumptionFormula_spec, List.foldr_nil]

end CSLibExtTest.Logics.LTL.FairReductionTests
