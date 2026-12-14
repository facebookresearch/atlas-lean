/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BridgeObservationGridRisk
import Mathlib.Tactic

open Finset InformationTheory

-- The stated Wiener second moments at times 1 and 4 give weighted residual second moment
-- 2/3 at time 2 after linear interpolation, for any finite ensemble with these moments.
example {O : Type*} [Fintype O] (w X : O → ℝ) (Y : Bool → O → ℝ) :
    let s := fun i : Bool => if i then (1:ℝ) else 4
    let dot := fun (f g : O → ℝ) => ∑ o,w o*f o*g o
    (∀ i j,dot (Y i) (Y j)=min (s i) (s j)) →
      (∀ i,dot X (Y i)=min 2 (s i)) → dot X X=2 →
      let r := fun o => X o-((2/3)*Y true o+(1/3)*Y false o)
      dot r r=2/3 := by
  intro s dot cov xy var r
  have h := bridge_observation_grid_risk w s Y X true false 2 (by norm_num [s])
    (by constructor <;> norm_num [s]) (by intro i; cases i <;> norm_num [s]) cov xy var
  convert h.1 using 1 <;> norm_num [s,r,dot]
