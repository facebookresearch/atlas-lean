/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicNumberAsymptotic

/-! These examples check the relative counting error and the composite count at integer cutoffs. -/

open Asymptotics Filter Topology

namespace MetaMathlibExt.CyclicNumberAsymptoticTest

open Classical in
example :
    let A (x : ℝ) : ℝ := ((Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card
    let cc (x : ℝ) : ℝ := ((Finset.Icc 1 ⌊x⌋₊).filter
      fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card
    Tendsto (fun x => (A x - cc x) / cc x) atTop (𝓝 0) :=
  cyclicCount_isEquivalent_compositeCyclicCount.1.isLittleO.tendsto_div_nhds_zero

open Classical in
example :
    (fun n : ℕ => (((Finset.Icc 1 n).filter
      fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card : ℝ)) ~[atTop]
      (fun n => n * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log (Real.log (Real.log n))) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    cyclicCount_isEquivalent_compositeCyclicCount.2.comp_tendsto tendsto_natCast_atTop_atTop

end MetaMathlibExt.CyclicNumberAsymptoticTest
