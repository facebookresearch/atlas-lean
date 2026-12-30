/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuantizedLifetimeInformation
import Mathlib.Tactic

open Real InformationTheory

-- At unit rate and step log 2, discarding the low bit retains exactly 8/9
-- of the available Fisher information.
example : let d := log 2
    let mass := fun (t : ℝ) (k : ℕ) => (1-exp (-t))*exp (-t)^k
    let score := fun t (k : ℕ) => t*(exp (-t)/(1-exp (-t))-k)
    let J := fun t => ∑' k : ℕ, mass t k*(score t k)^2
    J (2*d)/J d=8/9 := by
  intro d mass score J
  have cert := quantized_lifetime_information 1 d (by norm_num) (log_pos (by norm_num))
  have h := cert.2.2.2.2.1
  have q : exp (-d)=(1/2:ℝ) := by dsimp only [d]; rw [exp_neg,exp_log (by norm_num)]; norm_num
  have val : J (2*d)/J d=4*exp (-d)/(1+exp (-d))^2 := by
    simpa only [J,mass,score,neg_one_mul] using h
  rw [val,q]; norm_num
