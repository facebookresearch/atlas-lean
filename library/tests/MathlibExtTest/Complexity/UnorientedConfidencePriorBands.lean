/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnorientedConfidencePriorBands
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Sample the unlabelled confidence levels conditional on each possible
-- truth. Opposite priors produce the identical full table with every
-- orientation present. Even a whole interval about the fair prior fails.
example :
    let m : Fin 2 → ℚ := ![1/4,3/4]; let r : Fin 2 → ℚ := ![3/5,19/20]
    let q : Fin 2 → ℚ := ![1/2,17/18]; let Q := fun i => 1-q i
    let A := fun (v : Fin 2 → ℚ) i => v i*r i+(1-v i)*(1-r i)
    let T := fun (p : ℚ) v i j => p*(m i*A v i/p)*(m j*A v j/p)+
      (1-p)*(m i*(1-A v i)/(1-p))*(m j*(1-A v j)/(1-p))
    (∑ i,m i*A q i)=4/5 ∧ (∑ i,m i*A Q i)=1/5 ∧
      (∀ i j,T (4/5) q i j=T (1/5) Q i j) ∧ T (4/5) q 0 0=25/256 ∧
      ∀ p∈Set.Icc (2/5:ℚ) (3/5),∀ f∈Set.Icc (0:ℚ) 1,
        T p (![f,0] : Fin 2 → ℚ) 0 0<25/256 := by
  intro m r q Q A T; refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [m,A,q,r,Fin.sum_univ_succ]
  · norm_num [m,A,Q,q,r,Fin.sum_univ_succ]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [T,m,A,r,q,Q]
  · norm_num [T,m,A,r,q]
  · intro p hp f hf; let z := A (![f,0] : Fin 2 → ℚ) 0
    have bounds : 2/5≤z ∧ z≤3/5 := by dsimp [z,A,r]; constructor <;> linarith only [hf.1,hf.2]
    have pp : 0<p := by linarith only [hp.1]
    have rest : 0<1-p := by linarith only [hp.2]
    have dev : (z-p)^2≤1/25 := by
      nlinarith only [mul_nonneg (show 0≤1/5-(z-p) by linarith only [hp.1,bounds.2])
        (show 0≤1/5+(z-p) by linarith only [hp.2,bounds.1])]
    have var : 6/25≤p*(1-p) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
    change p*((1/4)*z/p)*((1/4)*z/p)+(1-p)*((1/4)*(1-z)/(1-p))*((1/4)*(1-z)/(1-p))<_
    field_simp; nlinarith only [dev,var]
