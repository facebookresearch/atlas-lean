/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCQIO

/-!
# Tests for ALCQIO concepts

With the concept names `Bool`, one role name and two individual names: the existential
restriction along an inverse role to a nominal and the qualified at-most restriction are
concepts; the formal inverse is an involution; truth and universal restriction unfold as their
abbreviations; the ALC concepts embed as ALCQI concepts, while a nominal is not an ALCQI concept.
-/

namespace CSLibExtTest.Logics.Modal.ALCQIO

open Cslib.Logic.Modal Cslib.Logic.Modal.ALCQIO

/-- The concepts over the concept names `Bool`, one role name and two individual names. -/
private abbrev TestConcept := Concept Bool Unit (Fin 2)

/-- `∃s⁻.{a}`: the existential restriction along an inverse role to a nominal. -/
example : TestConcept := Concept.exist (.inv ()) (Concept.nominal 0)

/-- `(≤ 2 s ⊤) ⊓ ¬A`, with a qualified at-most restriction. -/
example : TestConcept :=
  Proposition.and (Concept.atMost 2 (.name ()) Proposition.true) (.not (Concept.name true))

/-- The formal inverse is an involution: `(s⁻)⁻ = s`. -/
example (r : Role Unit) : r.inverse.inverse = r := by
  cases r <;> rfl

/-- Truth is `¬⊥`. -/
example : (Proposition.true : TestConcept) = .not .false :=
  rfl

/-- Universal restriction is `¬∃r.¬C`. -/
example (r : Role Unit) (C : TestConcept) :
    Concept.all r C = .not (Concept.exist r (.not C)) :=
  rfl

/-- Every ALC concept is an ALCQI concept. -/
private theorem isALCQI_ofALC (C : ALC.Concept Bool Unit) : (ofALC C : TestConcept).IsALCQI := by
  induction C with
  | atom A => trivial
  | false => trivial
  | not C ih => exact ih
  | or C D ihC ihD => exact ⟨ihC, ihD⟩
  | triangle s Cs ih => exact ih

/-- So is the embedded ALC concept `∃s.A ⊔ ¬B`. -/
example : (ofALC (.or (.triangle () fun _ => .atom true) (.not (.atom false))) :
    TestConcept).IsALCQI :=
  isALCQI_ofALC _

/-- A nominal is not an ALCQI concept, nor is an existential restriction to a nominal. -/
example : ¬ (Concept.nominal 0 : TestConcept).IsALCQI ∧
    ¬ (Concept.exist (.name ()) (Concept.nominal 1) : TestConcept).IsALCQI :=
  ⟨id, fun h => h ()⟩

end CSLibExtTest.Logics.Modal.ALCQIO
