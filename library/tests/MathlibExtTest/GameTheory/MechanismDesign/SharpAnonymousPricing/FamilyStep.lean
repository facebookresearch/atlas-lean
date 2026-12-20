/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep
import Mathlib.Tactic.NormNum

/-! # Tests for Case I.1 intercept-raise bullets and `apCurve` monotonicity

Tests `apCurve_mono` comparing the constant-zero curve to `1 - q` at price `2`, and guards with
`#guard_msgs` that `bullet1`, `bullet2`, `apCurve_mono`, `apRevenueAt_valueLaw`, and
`apRevenueAt_cons_equalRevenue` depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep

open Set
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem apCurve_mono_const :
    apCurve (N := 1) (fun _ _ => (0 : ℝ)) 2 ≤
      apCurve (N := 1) (fun _ q => 1 - q) 2 :=
  apCurve_mono (fun _ => le_rfl) (fun _ q hq => by linarith [hq.2]) (by norm_num)

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.bullet1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bullet1

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.bullet2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bullet2

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.apCurve_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms apCurve_mono

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.apRevenueAt_valueLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms apRevenueAt_valueLaw

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.apRevenueAt_cons_equalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms apRevenueAt_cons_equalRevenue

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep
