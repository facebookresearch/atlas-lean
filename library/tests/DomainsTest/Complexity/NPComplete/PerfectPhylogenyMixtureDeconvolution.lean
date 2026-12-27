/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

/-! # Certificates for two-state, two-sample deconvolution -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
open Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

example (h : twoStateTwoSampleDec ∈ NP) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      ∀ i : Instance, (WellFormed i ∧ ∃ T : CompleteTree (Fin i.numChars) 2,
        T.Generates (tensor i)) ↔ ∃ w : List Bool,
          w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) := by
  obtain ⟨p, R, hp, hr⟩ := h
  exact ⟨p, R, hp, fun i => by simpa [twoStateTwoSampleDec] using hr (bitEncode i)⟩

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution
