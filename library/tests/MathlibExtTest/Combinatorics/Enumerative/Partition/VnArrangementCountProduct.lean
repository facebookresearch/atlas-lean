/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

namespace MetaMathlibExt

-- At t = 0 the product is empty, whether the multiset is empty or not.
example : vnArrangementCount 1 (0 : Multiset ℤ) = 1 := by
  simpa using vnArrangementCount_one_eq_prod 0 (fun _ => 0)

example : vnArrangementCount 1 (Multiset.replicate 3 (0 : ℤ)) = 1 := by
  simpa using vnArrangementCount_one_eq_prod 0 (fun _ => 3)

-- With no ones, every zero must come after both of the higher letters.
example : vnArrangementCount 1
    (∑ i ∈ Finset.range (3 + 1), Multiset.replicate (if i = 1 then 0 else 1) (i : ℤ)) = 2 := by
  rw [vnArrangementCount_one_eq_prod]
  decide

-- Multiplicities (1, 2, 1) give two nontrivial binomial factors.
example : vnArrangementCount 1
    (∑ i ∈ Finset.range (2 + 1), Multiset.replicate (if i = 1 then 2 else 1) (i : ℤ)) = 9 := by
  rw [vnArrangementCount_one_eq_prod]
  decide

end MetaMathlibExt
