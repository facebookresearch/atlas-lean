/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BipartiteReturnTraceExtrema
import Mathlib.Tactic

/-! # Extrema of weighted bipartite return traces

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, random-walk matrices, pp. 35–37; §4.1, bipartite multigraphs, p. 82. Vadhan uses finite walk matrices and bipartite incidences. The irregular conditional walk and the trace equality cases are proved here. -/

open MathlibExt.Probability.BipartiteReturnTraceExtrema
namespace BipartiteReturnTraceExtremaTest
-- The uniform binary identity channel in this example returns to each of the two starting
-- states surely.
example : trace (fun i j : Bool ↦ if i=j then 1/2 else 0)
    (fun _ ↦ 1/2) (fun _ ↦ 1/2)=2 := by norm_num [trace,Fintype.sum_bool]
end BipartiteReturnTraceExtremaTest
