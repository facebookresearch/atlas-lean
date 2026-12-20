/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.EL
import Mathlib.Data.Fintype.EquivFin

open Cslib.Logic.Modal.ALC
open scoped Cslib.Logic

namespace ELTest

private abbrev TestConcept := Concept ℕ ℕ

-- Both name alphabets are countably infinite. The two restrictions use different roles.
example : Concept.IsEL (d⟨1⟩((.atom 0 : TestConcept).and (d⟨2⟩.true))) :=
  .existsRole 1 (.conj (.atom 0) (.existsRole 2 .top))

example : ¬ Concept.IsEL (.false : TestConcept) := by
  intro h
  cases h

example : ¬ Concept.IsEL (.not (.atom 0) : TestConcept) := by
  intro h
  cases h

-- Even a disjunction equivalent to an atom does not belong to the grammar.
example : ¬ Concept.IsEL (.or (.atom 0) (.atom 0) : TestConcept) := by
  intro h
  cases h

example : ¬ Concept.IsEL (d[1](.true : TestConcept)) := by
  intro h
  cases h

example : ¬ Concept.IsEL (d⟨1⟩((.atom 0 : TestConcept).and .false)) := by
  generalize he : d⟨1⟩((.atom 0 : TestConcept).and .false) = E
  intro h
  cases h with
  | @existsRole r C hC =>
    injection he with hr hArgs
    subst r
    have hc : (.atom 0 : TestConcept).and .false = C := congrFun hArgs PUnit.unit
    subst C
    cases hC with
    | conj _ hBot => cases hBot
  | _ => contradiction

example (C D : TestConcept) : TBox.ofEquivalence C D = [⟨C, D⟩, ⟨D, C⟩] := rfl

example (C D : TestConcept) (hC : C.IsEL) (hD : D.IsEL) :
    (TBox.ofEquivalence C D).IsEL := by
  simp [TBox.IsEL, TBox.ofEquivalence, hC, hD]

example : TBox.IsEL ([] : TBox ℕ ℕ) := by simp [TBox.IsEL]

-- Check both sides, including an inclusion after a repeated valid one.
example : ¬ TBox.IsEL ([⟨.false, .true⟩] : TBox ℕ ℕ) := by
  intro h
  cases (h ⟨.false, .true⟩ (by simp)).1

example : ¬ TBox.IsEL ([⟨.true, .true⟩, ⟨.true, .true⟩, ⟨.true, .false⟩] : TBox ℕ ℕ) := by
  intro h
  cases (h ⟨.true, .false⟩ (by simp)).2

end ELTest
