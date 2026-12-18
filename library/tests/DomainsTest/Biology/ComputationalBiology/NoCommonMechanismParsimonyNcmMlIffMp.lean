/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyNcmMlIffMp
import Mathlib.Tactic.FinCases

/-!
# Tests for agreement between maximum likelihood and maximum parsimony

For two candidate trees and two binary characters, the examples cover strict preference and ties.
-/

namespace DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyNcmMlIffMp

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

private theorem likelihood_le_iff {X : Type} (T U : UnrootedPhyloTree X)
    (χ : Fin 2 → X → Bool) :
    sSup (ncmLikelihoods T χ) ≤ sSup (ncmLikelihoods U χ) ↔
      totalLength U χ ≤ totalLength T χ := by
  let F : Fin 2 → UnrootedPhyloTree X := Fin.cases U (fun _ => T)
  have h := ncm_ml_iff_mp (by decide) F χ 0
  constructor
  · intro hle
    have hmin := h.mp (fun j => by
      fin_cases j
      · exact le_rfl
      · exact hle)
    exact hmin 1
  · intro hle
    have hmax := h.mpr (fun j => by
      fin_cases j
      · exact le_rfl
      · exact hle)
    exact hmax 1

-- Strict preference by likelihood is strict preference by parsimony.
example {X : Type} (T U : UnrootedPhyloTree X) (χ : Fin 2 → X → Bool) :
    sSup (ncmLikelihoods T χ) < sSup (ncmLikelihoods U χ) ↔
      totalLength U χ < totalLength T χ := by
  rw [lt_iff_not_ge, lt_iff_not_ge, likelihood_le_iff]

-- The candidates tie in likelihood exactly when their total lengths agree.
example {X : Type} (T U : UnrootedPhyloTree X) (χ : Fin 2 → X → Bool) :
    sSup (ncmLikelihoods T χ) = sSup (ncmLikelihoods U χ) ↔
      totalLength T χ = totalLength U χ := by
  rw [le_antisymm_iff, le_antisymm_iff, likelihood_le_iff, likelihood_le_iff, and_comm]

end DomainsTest.Biology.ComputationalBiology.NoCommonMechanismParsimonyNcmMlIffMp
