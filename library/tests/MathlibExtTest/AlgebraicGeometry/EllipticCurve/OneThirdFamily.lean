/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.OneThirdFamily
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the one-third family

Apply `MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j` over `ZMod 101` to both excluded
parameters and to the smooth parameters `2` and `24`, checking the discriminant and
j-invariant on the smooth locus.

Source: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve **5** (2012), no. 1, 99–113,
<https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf>, §1, equation (1-2), p. 101;
equation (3-1) and discriminant, p. 103; homogeneous equation in the proof of Theorem 1.1,
p. 104.
-/

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.OneThirdFamily

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

example : ¬ (WeierstrassCurve.deuringCurve (0 : ZMod 101) (0 ^ 2)).IsElliptic := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 0).2.1]
  simp

example : ¬ (WeierstrassCurve.deuringCurve (27 : ZMod 101) (27 ^ 2)).IsElliptic := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 27).2.1]
  simp

example : (WeierstrassCurve.deuringCurve (2 : ZMod 101) (2 ^ 2)).Δ = 64 := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 2).1]
  decide

private instance : (WeierstrassCurve.deuringCurve (2 : ZMod 101) (2 ^ 2)).IsElliptic := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 2).2.1]
  constructor <;> decide

example : (WeierstrassCurve.deuringCurve (2 : ZMod 101) (2 ^ 2)).j = 60 := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 2).2.2]
  rw [div_eq_iff (by decide)]
  decide

private instance : (WeierstrassCurve.deuringCurve (24 : ZMod 101) (24 ^ 2)).IsElliptic := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 24).2.1]
  constructor <;> decide

example : (WeierstrassCurve.deuringCurve (24 : ZMod 101) (24 ^ 2)).j = 0 := by
  rw [(MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j (p := 101) (by decide) (by decide) 24).2.2]
  simp

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.OneThirdFamily
