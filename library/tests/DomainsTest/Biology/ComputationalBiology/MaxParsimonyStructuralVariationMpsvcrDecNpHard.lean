/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Consequences
import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard
import Mathlib.Tactic.NormNum

/-!
# Tests for the NP-hardness of MPSV-CR for all positive weights

* `mpsvcrDec_npHard` applies to the haploid problem with the weights $k = l = 1$ and to the
  diploid problem with the weights $k = 3/2$ and $l = 1/3$.
* A polynomial-time decision procedure for the haploid problem with $k = l = 1$ would put NP in P.
-/

namespace DomainsTest.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation
open WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted
open MetaMathlibExt.ComplexityTheory

/-- Haploid MPSV-CR with the weights `k = l = 1` is NP-hard. -/
example : Cslib.Complexity.NPHard (mpsvcrDec 1 1 1) :=
  mpsvcrDec_npHard 1 (Or.inl rfl) 1 1 one_pos one_pos

/-- Diploid MPSV-CR with the weights `k = 3/2` and `l = 1/3` is NP-hard. -/
example : Cslib.Complexity.NPHard (mpsvcrDec 2 (3 / 2) (1 / 3)) :=
  mpsvcrDec_npHard 2 (Or.inr rfl) _ _ (by norm_num) (by norm_num)

/-- A polynomial-time decision procedure for haploid MPSV-CR with `k = l = 1` puts NP in P. -/
example (h : mpsvcrDec 1 1 1 ∈ P) : NP ⊆ P :=
  (mpsvcrDec_npHard 1 (Or.inl rfl) 1 1 one_pos one_pos).NP_subset_P h

end DomainsTest.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard
