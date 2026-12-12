/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedDrawColorIdentification
import Mathlib.Tactic

/-! # Identifying paired color counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut indicators, pp. 31–32; §4.1.1, random bipartite graphs, pp. 82–83. Vadhan uses two-color cuts and discusses random bipartite graphs. The paired draws without replacement and their inverse moment law are proved here. -/

open MathlibExt.Combinatorics.PairedDrawColorIdentification
namespace PairedDrawColorIdentificationTest
-- Drawing both distinct positions of a balanced two-color population gives sign product minus one.
example : distinctSum (fun b : Bool ↦ if b then 1 else -1) = -2 := by
  norm_num [distinctSum,Fintype.sum_bool]
end PairedDrawColorIdentificationTest
