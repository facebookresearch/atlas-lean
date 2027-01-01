/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.GeneralFrames

/-!
# Tests for general frames for tense logic

The extension of a valuation satisfies every clause of the definition: those for $\bot$, $\neg$,
$\vee$ and the two diamonds hold by definition, and those for $\wedge$, $\to$, $\Box$ and
$\blacksquare$ follow from the abbreviations. Every extension is an admissible set. Excluded
middle is valid in every general frame, and every set of worlds is admissible in the general
frame of a Kripke frame.
-/

open Cslib.Modal.Tense

namespace CSLibExtTest.Logics.Modal.GeneralFramesTests

variable (F : GeneralFrame) (V : F.Valuation) (p : Formula)

-- Falsity, negation and disjunction: `V(⊥) = ∅`, `V(¬φ) = X \ V(φ)`, `V(φ ∨ ψ) = V(φ) ∪ V(ψ)`.
example (q : Formula) : F.extension V .false = ∅ ∧ F.extension V (.not p) = (F.extension V p)ᶜ ∧
    F.extension V (.or p q) = F.extension V p ∪ F.extension V q :=
  ⟨rfl, rfl, rfl⟩

-- Conjunction: `V(φ ∧ ψ) = V(φ) ∩ V(ψ)`.
example (q : Formula) : F.extension V (.and p q) = F.extension V p ∩ F.extension V q := by
  change ((F.extension V p)ᶜ ∪ (F.extension V q)ᶜ)ᶜ = _
  rw [Set.compl_union, compl_compl, compl_compl]

-- Implication: `V(φ → ψ) = (X \ V(φ)) ∪ V(ψ)`.
example (q : Formula) : F.extension V (.imp p q) = (F.extension V p)ᶜ ∪ F.extension V q := rfl

-- The future box: `V(□φ) = X \ R⁻¹[X \ V(φ)]`.
example : F.extension V (box .future p) = (relPreimage F.rel (F.extension V p)ᶜ)ᶜ := rfl

-- The past box: `V(■φ) = X \ R[X \ V(φ)]`.
example : F.extension V (box .past p) = (relImage F.rel (F.extension V p)ᶜ)ᶜ := rfl

-- The future diamond: `V(◇φ) = R⁻¹[V(φ)]`.
example : F.extension V (dia .future p) = relPreimage F.rel (F.extension V p) := rfl

-- The past diamond: `V(◆φ) = R[V(φ)]`.
example : F.extension V (dia .past p) = relImage F.rel (F.extension V p) := rfl

-- Every extension is an admissible set.
example : F.extension V p ∈ F.admissible := by
  induction p with
  | atom a => exact (V a).2
  | false => exact F.empty_mem
  | not p ih => exact F.compl_mem _ ih
  | or p q ihp ihq => exact F.union_mem _ ihp _ ihq
  | triangle d ps ih =>
    cases d
    · exact F.preimage_mem _ (ih PUnit.unit)
    · exact F.image_mem _ (ih PUnit.unit)

-- Excluded middle is valid in every general frame.
example : F.Valid (.or (.atom 0) (.not (.atom 0))) := fun V ↦ by
  simp [GeneralFrame.extension]

-- In the general frame of a Kripke frame, every set of worlds is admissible.
example (K : KripkeFrame) (Y : Set K.World) : Y ∈ K.toGeneralFrame.admissible := trivial

end CSLibExtTest.Logics.Modal.GeneralFramesTests
