/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

/-!
# Consequences of the unit two-sphere restriction lower bound

Finite admissible exponents are at least three; in particular, exponent two
cannot satisfy the extension estimate.
-/

@[expose] public section

open scoped ENNReal
open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

example (p : ENNReal) (hp : FiniteAdmissibleExponent p) : 3 ≤ p := by
  exact lowerBoundThree_holds.trans (sInf_le hp)

example : ¬ ExtensionEstimate 2 := by
  intro h
  have hp : FiniteAdmissibleExponent 2 := ⟨by norm_num, by norm_num, h⟩
  have hbound : (3 : ENNReal) ≤ 2 := lowerBoundThree_holds.trans (sInf_le hp)
  norm_num at hbound

end MathlibExtTest.Analysis.SphereRestrictionExponentLowerBoundThreeHolds
