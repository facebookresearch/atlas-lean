/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MultinomialRiskOptimism
import Mathlib.Tactic

open Finset InformationTheory

-- With four training labels and half-shrinkage toward a uniform binary forecast,
-- the in-sample Brier loss understates test loss by exactly one ninth.
example : let p := fun i : Bool => if i then (2/3:ℝ) else 1/3
    let E := fun i (F : ℝ → ℝ) =>
      Nat.rec (motive := fun _ => ℝ → ℝ) F (fun _ G x => p i*G (x+1/4)+(1-p i)*G x) 4 0
    let loss := fun r t : ℝ => t*(1-r)^2+(1-t)*r^2
    (∑ i,E i fun f => loss ((1/2)*f+1/4) (p i)) -
      (∑ i,E i fun f => loss ((1/2)*f+1/4) f) = 1/9 := by
  intro p E loss
  have h := (multinomial_risk_optimism p (fun _ => 1/2) (fun _ => 1/4) 2).1
  convert h using 1; norm_num [p,Fintype.sum_bool]
