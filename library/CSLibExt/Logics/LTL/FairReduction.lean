/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.FairInitialPaths
public import CSLibExt.Logics.LTL.ModelChecking
public import CSLibExt.Logics.LTL.OmegaWordBridge

/-!
# Fair LTL satisfaction reduces to ordinary LTL implication

For a labelled transition system with initial states and a state labelling, fair satisfaction
`T ⊨_A φ` (every fair initial path satisfies `φ`, as packaged by
`WantedExt.Logic.FairInitialPathsWanted.FairPathSemantics`) is equivalent to ordinary
satisfaction `Cslib.LTL.ModelChecking.Models` of the implication `A → φ` by all initial runs,
both read under the valuation that makes an atom true at a state exactly when the state's label
contains it.

The bridge has two parts: the initial paths are exactly the runs accepted by
`Cslib.LTL.ModelChecking.IsRun`, and truth on a path read as a run is truth of the ω-word
semantics on the path read as an ω-word (`Cslib.LTL.satisfies_iff_word_satisfies`). Neither part,
nor the reduction, needs the absence of terminal states or any realizability hypothesis: when no
fair initial path exists both sides hold vacuously.
-/

@[expose] public section

namespace Cslib.LTL.Fairness

open WantedExt.Logic.FairInitialPathsWanted

variable {State Label Atom : Type*} {lts : LTS State Label} {initial : Set State}
  {labelling : State → Set Atom}

/-- The valuation of a fair-path semantics is label membership: an atom `p` is true at a state
`s` exactly when `p` belongs to the label set of `s`. -/
theorem valuation_eq (S : FairPathSemantics lts initial labelling) :
    S.valuation = fun s p => p ∈ labelling s :=
  funext fun s => funext fun p => propext (S.valuation_spec s p)

/-- A state sequence is an initial path of a fair-path semantics exactly when, read as an ω-word,
it is an initial infinite run in the sense of ordinary LTL model checking
(`Cslib.LTL.ModelChecking.IsRun`): its first state is initial and every adjacent pair of states
has a transition. -/
theorem mem_initialPaths_iff_isRun (S : FairPathSemantics lts initial labelling)
    (w : ωSequence State) :
    (⇑w : ℕ → State) ∈ S.initialPaths ↔ ModelChecking.IsRun lts initial w := by
  rw [S.initialPaths_spec, S.paths_spec, ModelChecking.isRun_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- An LTL formula holds on a state sequence in a fair-path semantics exactly when it holds, in
the ω-word semantics under the label-membership valuation, on that sequence read as an ω-word. -/
theorem holds_iff_word_satisfies (S : FairPathSemantics lts initial labelling)
    (w : ωSequence State) (φ : Formula Atom) :
    S.holds (⇑w) φ ↔ Word.Satisfies (fun s p => p ∈ labelling s) w φ := by
  rw [S.holds_spec, valuation_eq S]
  exact satisfies_iff_word_satisfies _ φ (⇑w)

/-- An implication holds on a state sequence in a fair-path semantics exactly when truth of its
premise on that sequence implies truth of its conclusion. -/
theorem holds_imp_iff (S : FairPathSemantics lts initial labelling) (run : ℕ → State)
    (φ ψ : Formula Atom) :
    S.holds run (Formula.imp φ ψ) ↔ (S.holds run φ → S.holds run ψ) := by
  rw [S.holds_spec, S.holds_spec, S.holds_spec, Satisfies.imp_iff]

/-- **Fair LTL satisfaction reduces to ordinary LTL implication.** Let `S` be a fair-path
semantics for a labelled transition system `lts` with initial states `initial` and state
labelling `labelling`, let `A` be a list of fairness constraints (the fairness assumption is
their conjunction `S.assumptionFormula A`), and let `φ` be an LTL formula. Then every fair
initial path satisfies `φ` (`S.satisfiesFair A φ`) if and only if every initial infinite run of
`lts` satisfies the implication `A → φ`, that is `¬A ∨ φ`, in the ordinary sense
`Cslib.LTL.ModelChecking.Models`, under the valuation that makes an atom true at a state exactly
when the state's label contains it.

Neither the absence of terminal states nor realizability of `A` is assumed: if no fair initial
path exists, both sides hold.

Sources: C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
Remark 5.44; J.-P. Katoen, *Model Checking*, Lecture 14: Fairness, RWTH Aachen, 2019,
slide 24. -/
theorem satisfiesFair_iff_models_imp (S : FairPathSemantics lts initial labelling)
    (A : List (FairnessConstraint Atom)) (φ : Formula Atom) :
    S.satisfiesFair A φ ↔
      ModelChecking.Models lts initial (fun s p => p ∈ labelling s)
        (Formula.imp (S.assumptionFormula A) φ) := by
  rw [S.satisfiesFair_spec]
  constructor
  · intro h w hw
    have hinit : (⇑w : ℕ → State) ∈ S.initialPaths := (mem_initialPaths_iff_isRun S w).mpr hw
    rw [← holds_iff_word_satisfies S, holds_imp_iff]
    intro hA
    exact h (⇑w) hinit
      ((S.fairPaths_spec A _).mpr ⟨((S.initialPaths_spec _).mp hinit).1, hA⟩)
  · intro h run hinit hfair
    have hrun : ModelChecking.IsRun lts initial (⟨run⟩ : ωSequence State) :=
      (mem_initialPaths_iff_isRun S ⟨run⟩).mp hinit
    have himp := (holds_iff_word_satisfies S ⟨run⟩ _).mpr (h ⟨run⟩ hrun)
    exact (holds_imp_iff S run _ _).mp himp ((S.fairPaths_spec A run).mp hfair).2

/-- The reduction for the constructed semantics `fair_initial_path_semantics` of a transition
system without terminal states: every fair initial path satisfies `φ` exactly when every initial
infinite run satisfies `A → φ` under the label-membership valuation, where the assumption formula
is the conjunction of the LTL translations of the constraints in `A`. -/
theorem fair_initial_path_semantics_satisfiesFair_iff_models_imp
    (noTerminal : ∀ s, ¬ lts.IsTerminal s) (A : List (FairnessConstraint Atom))
    (φ : Formula Atom) :
    (fair_initial_path_semantics lts initial labelling noTerminal).satisfiesFair A φ ↔
      ModelChecking.Models lts initial (fun s p => p ∈ labelling s)
        (Formula.imp
          ((fair_initial_path_semantics lts initial labelling noTerminal).assumptionFormula A)
          φ) :=
  satisfiesFair_iff_models_imp _ A φ

/-- If no initial path is fair, every LTL formula is satisfied under the assumption. -/
theorem satisfiesFair_of_forall_not_fair (S : FairPathSemantics lts initial labelling)
    (A : List (FairnessConstraint Atom))
    (h : ∀ run, run ∈ S.initialPaths → run ∉ S.fairPaths A) (φ : Formula Atom) :
    S.satisfiesFair A φ :=
  (S.satisfiesFair_spec A φ).mpr fun run hinit hfair => (h run hinit hfair).elim

end Cslib.LTL.Fairness
