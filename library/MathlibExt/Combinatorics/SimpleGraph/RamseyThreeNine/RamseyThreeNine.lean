/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement restates the value for R(3,9) from the Known values table in
`SqueezeBench/Problems/Ramsey3/README.md` (leansolving/SqueezeBench, revision
e2e19eef093a77882da57f348def029533ec2d5e, P. Manrique, H. Xia and S. Szeider)
(not read; unverified). The table is licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CyclicLower
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.UpperThirtySix

/-!
# The Ramsey number for triangles and independent nine-sets

A circulant gives the lower bound. For the upper bound we sum edge inequalities
for the graphs induced outside closed neighborhoods. The critical edge bound at
order 27 uses weights on independent six-sets of the possible cores.

## References

* [J. G. Kalbfleisch, *Chromatic Graphs and Ramsey's Theorem*
  (Ph.D. thesis, University of Waterloo, 1966, lower bound)][kalbfleisch1966Chromatic]
  (not read; unverified).
* C. Grinstead and S. Roberts, *On the Ramsey numbers R(3,8) and R(3,9)*,
  J. Combin. Theory Ser. B 33 (1982), 27–51 (upper bound) (not read; unverified).
-/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

open _root_.SimpleGraph

/-- **The value of $R(3, 9)$.** The classical Ramsey number $R(3, 9)$ equals $36$.

Source: Kalbfleisch (1966), op. cit. (lower bound); Grinstead and Roberts
(1982), op. cit. (upper bound); Radziszowski, DS1; OEIS A000791; listed in
SqueezeBench `SqueezeBench/Problems/Ramsey3/README.md`. -/
public theorem graphRamsey_three_nine : graphRamsey 3 9 = 36 := by
  refine le_antisymm ?_ ThreeSeven.ThreeNine.lower
  rw [graphRamsey_eq_sInf]
  exact Nat.sInf_le ThreeSeven.ThreeNine.upper

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
