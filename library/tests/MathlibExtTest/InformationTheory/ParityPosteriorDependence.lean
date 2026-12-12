/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParityPosteriorDependence
import Mathlib.Tactic

open InformationTheory

-- For mutually independent bits with two fair inputs and a single nuisance bit of success
-- probability 1/4, the even and odd posterior covariances are +1/8 and -1/8.
example : let cell := fun (u : ℝ) (a b : Bool) => (1/4:ℝ)*(if a=b then u else 1-u)
    let Z := fun u => cell u false false+cell u false true+cell u true false+cell u true true
    let C := fun u => cell u true true/Z u-
      ((cell u true false+cell u true true)/Z u)*((cell u false true+cell u true true)/Z u)
    C (3/4)=1/8 ∧ C (1/4)= -1/8 := by
  intro cell Z C
  have h := parity_posterior_dependence (1/2) (1/2) [1/4]
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by simp [Set.mem_Icc]; norm_num)
  constructor
  · convert h.2.1 using 1 <;> norm_num [cell,Z,C]
  · convert h.2.2.1 using 1 <;> norm_num [cell,Z,C]
