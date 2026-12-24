/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.RelevantLambek.OverOnly

open MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted
open Cslib.RelevantLambek (Derivable)

private abbrev p : Formula := .prim 0
private abbrev q : Formula := .prim 1

-- In the fragment, the entirely marked context in promotion can be empty.
example : lambekCalculusWithRelevantModality.val [] (.bang (.over p p)) := by
  apply (lambekCalculusWithRelevantModality.property.2 _ (.bang (.over p p))
    ⟨trivial, trivial⟩ (by simp)).mpr
  exact OverDerivation.promote (Γ := []) (.overR (.ax p))

-- A single marked argument can cross the function and supply both of its inputs.
example : Derivation false [.bang p, .over (.over q p) p] q := by
  apply (lambekCalculusWithRelevantModality.property.2 _ q trivial
    (by simp [p, q, Formula.prim, OverOnly])).mp
  apply Derivable.permLeft (Δ₁ := []) (Δ₂ := []) (Γ := [.over (.over q p) p])
  apply Derivable.contract (Δ₁ := [.over (.over q p) p]) (Δ₂ := [])
  apply Derivable.derelict (Γ₁ := [.over (.over q p) p]) (Γ₂ := [.bang p])
  apply Derivable.derelict (Γ₁ := [.over (.over q p) p, p]) (Γ₂ := [])
  exact Derivable.overL (Δ₁ := []) (Δ₂ := [p]) (.ax p)
    (Derivable.overL (Δ₁ := []) (Δ₂ := []) (.ax p) (.ax q))

-- Left division is excluded even when it occurs inside a marked denominator.
example : ¬ OverOnly (.over p (.bang (.under q p))) := by simp [OverOnly]

-- A left-division introduction can discharge the only hypothesis in the full calculus,
-- but no rule of the restricted calculus has such a conclusion.
example : lambekCalculusWithRelevantModality.val [] (.under p p) :=
  Derivable.underR (.ax p)

example : ¬ Derivation false [] (.under p p) := by
  have aux {Γ : List Formula} {A : Formula} (d : OverDerivation Γ A) :
      Γ = [] → A ≠ .under p p := by
    cases d <;> simp
  intro d
  exact aux d rfl rfl
