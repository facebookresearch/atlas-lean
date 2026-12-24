/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  Domains.Biology.CancerGenomics.LeukaemicStemCellExtinctionNotZeroStableOfOneLtReproductionNumber
import DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinction

/-! Instability of zero for the concrete model with maturation and division rates both one and
return rate `2 / (1 + A)`. -/

namespace DomainsTest.Biology.CancerGenomics
namespace LeukaemicStemCellExtinctionNotZeroStableOfOneLtReproductionNumber

open LeukaemicStemCellExtinction
open WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

example : ¬ (exampleModel 2 two_pos).ZeroStable :=
  not_zeroStable_of_one_lt_reproductionNumber _ ((example_threshold 2 two_pos).2 one_lt_two)

end LeukaemicStemCellExtinctionNotZeroStableOfOneLtReproductionNumber
end DomainsTest.Biology.CancerGenomics
