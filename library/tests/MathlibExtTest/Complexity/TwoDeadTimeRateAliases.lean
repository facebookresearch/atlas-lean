/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoDeadTimeRateAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The two mixtures are genuinely interior. Direct tilted short/long components
-- agree for two different input intensities at every discount, not just four.
open Real in
example (s : ℝ) :
    let K := fun l p : ℝ => l*(p*exp (-(l+s)*log (3/2))+(1-p)*exp (-(l+s)*log 3))
    K 1 (2/3)=K 2 (1/2) := by
  intro K
  have de a (l : ℝ) : exp (-(l+s)*log a)=exp (-l*log a)*exp (-s*log a) := by
    rw [←exp_add]; congr 1; ring
  have two a (pa : 0<a) : exp (-(2:ℝ)*log a)=(1/a)^2 := by
    rw [show -(2:ℝ)*log a= -(log a+log a) by ring,exp_neg,exp_add,exp_log pa]; ring
  dsimp only [K]; rw [de,de,de,de,
    two _ (by norm_num),two _ (by norm_num)]; norm_num [exp_neg,exp_log]; ring

-- Discounted long gaps terminate the cycle, whereas short gaps restart it. The
-- random-time mixture enters the renewal equation before the geometric sum.
open Real in
example (l s d e p F : ℝ) (pl : 0 < l) (ps : 0 < s) (pp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let tail := p*exp (-(l+s)*d)+(1-p)*exp (-(l+s)*e)
    let long := l/(l+s)*tail; let short := l/(l+s)*(1-tail)
    let K := l*p*exp (-l*d)*exp (-s*d)+l*(1-p)*exp (-l*e)*exp (-s*e)
    F=long+short*F → F=K/(s+K) := by
  intro tail long short K eq
  have pos : 0<tail := add_pos (mul_pos pp.1 (exp_pos _)) (mul_pos (sub_pos.mpr pp.2) (exp_pos _))
  have split a : exp (-(l+s)*a)=exp (-l*a)*exp (-s*a) := by rw [←exp_add]; congr 1; ring
  have k : K=l*tail := by dsimp only [K,tail]; rw [split,split]; ring
  dsimp only [long,short] at eq; field_simp [(add_pos pl ps).ne'] at eq
  rw [k]; apply (eq_div_iff (add_pos ps (mul_pos pl pos)).ne').mpr; linear_combination eq
