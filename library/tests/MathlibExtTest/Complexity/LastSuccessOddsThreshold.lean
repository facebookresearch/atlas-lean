/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LastSuccessOddsThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (s : ℕ → ℕ → ℝ) (ok : ∀ j i,s j i∈Set.Icc (0:ℝ) 1) :
    let Q := fun n => (2/3:ℝ)^n
    let pay := Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (0:ℝ)) (fun n f h =>
      (2/3)*f (2*h)+(1/3)*(s n h*Q n+(1-s n h)*f (2*h+1)))
    pay 3 0≤4/9 := by
  intro Q pay
  have h := (last_success_odds_threshold (fun _ => (1:ℝ)/3)
    (fun _ => ⟨by norm_num,by norm_num⟩)).2.1 3 0 |>.2 s ok
  norm_num at h
  have calcV : Nat.rec (motive := fun _ => ℝ) 0
      (fun n v => 2/3*v+1/3*max ((2:ℝ)^n/3^n) v) 3=4/9 := by
    let step := fun (n : ℕ) (v : ℝ) => 2/3*v+1/3*max ((2:ℝ)^n/3^n) v
    change step 2 (step 1 (step 0 0))=4/9
    norm_num [step]
  rw [calcV] at h; simpa [pay,Q,div_pow] using h
