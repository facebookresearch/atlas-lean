/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.CSPOperationalSemantics
import CSLibExt.Foundations.Semantics.LTS.CSPObservations

/-! Tests of CSP firing rules, binding and observable traces. -/

namespace Cslib.CSP

private abbrev Proc := State.{0, 0} Bool
private abbrev lts := operationalSemantics.{0, 0} Bool
local notation "doneState" => (Term.omega trivial : Proc)
local notation "bit" => some (some true)

example : lts.IsTerminal .stop := by intro x Q h; cases h
example : lts.IsTerminal doneState := by intro x Q h; cases h

/- The input variable determines the continuation, even after embedding ordinary syntax. -/
private def input : Term Bool False PEmpty.{1} :=
  .prefix Set.univ fun a => if a.val then .skip else .stop

private def receive : Proc := input.weaken False.elim

private theorem receive_true : Step receive bit .skip := .prefix (Set.mem_univ true)
example : Step receive (some (some false)) .stop := .prefix (Set.mem_univ false)

example : [some true, none] ∈ (lts.cspObservations receive).1.1 := by
  apply LTS.mem_csp_traces_iff.mpr
  exact ⟨⟨[true], .inr rfl⟩, doneState,
    LTS.SMTr.fromMTr (.stepL receive_true (.single _ Step.skip))⟩

/- Unfolding the outer recursion substitutes beneath the inner binder without replacing it. -/
private def nested : Proc := .mu (.mu (.internal (.var (some none)) (.var none)))

example : Step nested none (.mu (.internal (nested.weaken id) (.var none))) := .mu
example : Step (.mu (.var none) : Proc) none (.mu (.var none)) := .mu

example (S : ℕ → Proc) (n : ℕ) : Step (.indexed S) none (S n) := .indexed n

/- Silent steps preserve the competing branch, but termination makes the choice. -/
example : Step (.external receive (.internal .stop .skip)) none (.external receive .skip) :=
  .externalTauRight .internalRight
example : Step (.external .skip receive) (some none) doneState := .externalLeft .skip
example : Step (.seq .skip receive) none receive := .seqTick .skip
example : Step (.seq receive .stop) bit (.seq .skip .stop) := .seq receive_true (by simp)
example : Step (.hide receive {true}) none (.hide .skip {true}) := .hideInside receive_true rfl
example : Step (.hide receive ∅) bit (.hide .skip ∅) := .hideOutside receive_true (by simp)
example : Step (.hide .skip Set.univ) (some none) doneState := .hideTick .skip

/- Completion supplies the missing identity, not a second image for an event in the domain. -/
private def swapTrue (a b : Bool) : Prop := a = true ∧ b = false

example : (Renaming.complete swapTrue).rel false false := .inr ⟨by simp [swapTrue], rfl⟩
example : Step (.rename receive (.complete swapTrue)) (some (some false))
    (.rename .skip (.complete swapTrue)) := .renameEvent receive_true (.inl ⟨rfl, rfl⟩)

example (Q : Proc) :
    ¬ Step (.rename (.prefix {true} fun _ => .skip) (.complete swapTrue)) bit Q := by
  intro h
  obtain ⟨_, _, _, ⟨_, heq⟩, _⟩ := (rename_complete_iff (by
    intro a P' ha
    cases ha with
    | «prefix» hm => exact ⟨false, hm, rfl⟩)).mp h
  cases heq

example (R : Renaming Bool) : Step (.rename .skip R) (some none) doneState := .renameTick .skip
example (R : Renaming Bool) :
    Step (.rename (.internal receive .skip) R) none (.rename receive R) :=
  .renameTau .internalLeft

/- A partner that cannot communicate blocks a synchronized event only. -/
example (Q : Proc) : ¬ Step (.parallel receive Set.univ .stop) bit Q := by
  intro h
  cases h with
  | parallelLeft _ ha | parallelRight _ ha => exact ha trivial
  | parallelSync _ hq _ => cases hq

example : Step (.parallel receive Set.univ receive) bit (.parallel .skip Set.univ .skip) :=
  .parallelSync receive_true receive_true trivial
example : Step (.parallel .stop ∅ receive) bit (.parallel .stop ∅ .skip) :=
  .parallelRight receive_true (by simp)

/- Each component's tick becomes silent before the joint tick. -/
example (X : Set Bool) : lts.MTr (.parallel .skip X .skip) [none, none, some none] doneState :=
  .stepL (Step.parallelTickLeft .skip) (.stepL (Step.parallelTickRight .skip)
    (.single _ Step.parallelDone))
example (X : Set Bool) (Q : Proc) : ¬ Step (.parallel doneState X .skip) (some none) Q := by
  intro h
  cases h

end Cslib.CSP
