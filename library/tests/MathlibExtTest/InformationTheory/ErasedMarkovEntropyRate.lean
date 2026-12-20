/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasedMarkovEntropyRate

open InformationTheory.ErasedMarkov Filter Real
open scoped Topology

-- With no erasures and an unbiased transition, each output bit has entropy log 2.
example : let em := fun (b : Bool) (z : Fin 3) =>
      if z = 0 then (0:ℝ) else if z = (if b then 2 else 1) then 1 else 0
    let mass := Nat.rec (motive := fun n => ℝ → (Fin n → Fin 3) → ℝ) (fun _ _ => 1)
      (fun _ rec u x => (1-u)*em false (x 0)*rec (1/2) (Fin.tail x) +
        u*em true (x 0)*rec (1/2) (Fin.tail x))
    Tendsto (fun n : ℕ => (∑ w, negMulLog (mass n (1/2) w)) / (n:ℝ)) atTop (𝓝 (log 2)) := by
  have h := (erased_markov_entropy_rate (t := 1/2) (d := 0) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2
  have es : (∑' j : ℕ, (0:ℝ)^j * binEntropy (1/2)) = log 2 := by
    rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj]), pow_zero, one_mul]
    exact binEntropy_eq_log_two.mpr (by norm_num)
  norm_num at h ⊢
  rwa [es] at h
