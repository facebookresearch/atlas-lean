/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedKColorability

/-! # GRAPH K-COLORABILITY belongs to NP for every fixed K: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.FixedKColorability

-- The theorem, in the form stated for the problem.
example (k : ℕ) (hk : 4 ≤ k) : fixedKColorabilityDec k ∈ Cslib.Complexity.NP :=
  fixedKColorability_mem_NP k hk

-- Four colors.
example : fixedKColorabilityDec 4 ∈ Cslib.Complexity.NP :=
  fixedKColorability_mem_NP 4 le_rfl

-- Three colors, outside the wanted statement's range, from the theorem for every `k`.
example : fixedKColorabilityDec 3 ∈ Cslib.Complexity.NP :=
  fixedKColorabilityDec_mem_NP 3

#print axioms fixedKColorabilityDec_mem_NP
#print axioms fixedKColorability_mem_NP

end
