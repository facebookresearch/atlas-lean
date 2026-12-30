/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingDefs
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Soundness
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Verifier
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Visibility

/-!
# Upward planarity testing belongs to NP

Straightening proves soundness of the triangular extension, and completing an upward
drawing proves completeness. The verifier uses ranks and the active labels only.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

/-- The bitstring decision problem for straight-line upward planarity testing belongs to NP. -/
public theorem upwardPlanarityTesting_mem_NP :
    upwardPlanarityTestingDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  memNP_of_extension fun i h => ⟨extension_of_feasible i h, feasible_of_extension i⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
