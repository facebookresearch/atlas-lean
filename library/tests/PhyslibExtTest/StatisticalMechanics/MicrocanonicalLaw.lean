/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.MicrocanonicalLaw

open WantedExt.StatisticalMechanics

namespace PhyslibExtTest.StatisticalMechanics.MicrocanonicalLaw

#check @microcanonicalLaw

-- The microcanonical entropy `log g` is nonnegative, since an attained shell is nonempty.
example {X : Type*} [Fintype X] (E : X → ℝ) (u : ℝ) (hu : ∃ x : X, E x = u) :
    0 ≤ Chemistry.FiniteEnsembles.shannonEntropy
      (fun x => ((microcanonicalLaw X E u hu).1 x).toReal) := by
  rw [(microcanonicalLaw X E u hu).2.2.2]
  exact Real.log_nonneg (by exact_mod_cast (microcanonicalLaw X E u hu).2.1)

end PhyslibExtTest.StatisticalMechanics.MicrocanonicalLaw
