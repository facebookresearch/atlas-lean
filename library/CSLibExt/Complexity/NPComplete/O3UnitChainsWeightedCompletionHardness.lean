/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs

import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion.Internal.PolyTime

/-!
# SAT reduces to the three-machine unit open shop with chains

The objective is the sum of the weighted completion times of the jobs. The reduction preserves
acceptance on every bit string, including malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

/-- **SAT reduces to OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003). -/
public theorem satDec_polyManyOneRed_o3UnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsWeightedCompletionDec := by
  obtain ⟨F, hF, hred⟩ := Internal.Windows.reduction
  exact ⟨F, hF, fun x => (hred x).1⟩

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
