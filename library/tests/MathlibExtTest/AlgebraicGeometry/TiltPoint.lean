/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TiltPoint

/-! The element of the integral tilt given by the compatible system of roots: its image under
Fontaine's map, and its value at the tilt of a point. -/

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.AlgebraicGeometry.IntegralTiltModels

variable {p : ℕ} [Fact p.Prime] {P : PerfectoidPair p} [D : IntegralInput p P]

example : (theta P (WittVector.teichmuller p (rootElement p P)) : P.ring) = D.roots 0 := by
  rw [WittVector.fontaineTheta_teichmuller]
  exact sharp_root p P

variable (M : TiltModel p P)

example : rootElement p P ∈ M.integralPlus := by
  rw [TiltModel.mem_integralPlus]
  exact P.mem_plus_of_isTopologicallyNilpotent
    isPseudouniformizer_sharp_rootElement.isTopologicallyNilpotent

-- The isomorphism with the powerbounded subring of the tilt takes it to a pseudouniformizer.
example : HuberPair.IsPseudouniformizer (P := M.pair.toHuberPair)
    (M.integralEquiv (rootElement p P) : M.pair.ring) := by
  rw [TiltModel.coe_integralEquiv]
  exact M.isPseudouniformizer_integralMap isPseudouniformizer_sharp_rootElement

example (v : P.toHuberPair.Space) : ¬(M.tiltPoint v).1.relation.vle
    (TiltModel.integralMap p P M (rootElement p P)) 0 := by
  have h := M.tiltPoint_vle_integralMap_iff v (rootElement p P) 0
  rw [map_zero, sharp_zero] at h
  rw [h]
  let := v.1.relation
  exact mt ValuativeRel.valuation_eq_zero_iff.mpr
    (isPseudouniformizer_sharp_rootElement.isUnit.map v.1.valuation).ne_zero
