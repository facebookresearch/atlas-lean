/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SterileFemaleContamination
import Mathlib.Tactic.NormNum

/-! # Tests for sterile-female contamination at zero and at the critical rate -/

open Domains.Biology.Epidemiology.SterileFemaleContamination

namespace DomainsTest.Biology.Epidemiology.SterileFemaleContamination

example (p : WildMosquitoParams) (hN : 1 < p.wildOffspringNumber) :
    ∃ x, (∀ i, 0 < x i) ∧ p.wildMosquitoField 0 x = 0 :=
  ⟨_, releaseFree_mosquitoEquilibrium p hN⟩

example {W μ B L : ℝ} (hW : 0 < W) (hμ : 0 < μ) (hB : 0 < B) (hL : 0 < L) :
    Real.sqrt (B * (0 * L / μ / (W / μ))) < 1 := by
  apply (sterileFemale_contamination_bound hW hμ hB (c := 0) ⟨le_rfl, zero_le_one⟩ hL).1.mpr
  simpa only [zero_mul] using div_pos hW hB

example {μ : ℝ} (hμ : 0 < μ) :
    ¬Real.sqrt (2 * ((1 / 2) * 4 / μ / (4 / μ))) < 1 := by
  rw [(sterileFemale_contamination_bound (W := 4) (B := 2) (c := 1 / 2) (L := 4)
    (by norm_num) hμ (by norm_num) (by norm_num [Set.mem_Icc]) (by norm_num)).1]
  norm_num

end DomainsTest.Biology.Epidemiology.SterileFemaleContamination
