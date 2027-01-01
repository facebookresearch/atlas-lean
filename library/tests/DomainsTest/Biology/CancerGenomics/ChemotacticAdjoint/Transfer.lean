/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Transfer

/-!
# Adjoint solutions represented twice

Under the model assumptions with matching coefficients, check that an adjoint solution
constructed from a simultaneous limit along a nontrivial filter yields a solution
of the field equations with the same three L² values as the limit.
-/

open MeasureTheory Filter
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {M : Model} {c : CostData} {ū : Control} {μb φb σb : SpaceTime → ℝ}
    {D : Data M.Ω M.T} {w : Fields M.Ω M.T} (hd : Matches M c ū μb φb σb D)
    (hM : M.Assumptions) {L : Filter ℕ} [L.NeBot] {R : ℕ → Run D} (hw : Limits L R w) :
    ∃ w', Equations D w' ∧ w'.p = w.p ∧ w'.q = w.q ∧ w'.r = w.r := by
  obtain ⟨w', he, hp, hq, hr⟩ := hd.fields hM (hd.solution hM hw)
  exact ⟨w', he, Lp.ext hp, Lp.ext hq, Lp.ext hr⟩
