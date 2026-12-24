/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.PALFormula

namespace Cslib.Epistemic.PALFormula

variable (φ ψ : PALFormula ℕ Bool)

example : φ.imp ψ = .neg (.conj φ (.neg ψ)) := rfl

example : φ.iff ψ = .conj (φ.imp ψ) (ψ.imp φ) := rfl

example (p : ℕ) : (bot p : PALFormula ℕ Bool) = .conj (.atom p) (.neg (.atom p)) := rfl

example : (know true (bot 0) : PALFormula ℕ Bool).IsBasic := by
  repeat' constructor

-- The same announcement syntax is available in both argument positions.
example : (announce (announce φ ψ) (announce ψ φ)).toAnnFormula =
    .announce (.announce φ.toAnnFormula ψ.toAnnFormula)
      (.announce ψ.toAnnFormula φ.toAnnFormula) := rfl

example : (know true (φ.conj ψ.neg)).toAnnFormula =
    .know true (.conj φ.toAnnFormula (.neg ψ.toAnnFormula)) := rfl

example : ¬ (know false (φ.imp (.announce ψ φ))).IsBasic := by
  simp [IsBasic, toAnnFormula, AnnFormula.conj, AnnFormula.neg, AnnFormula.IsBasic]

end Cslib.Epistemic.PALFormula
