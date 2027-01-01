/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedPairOrientationRisk
import Mathlib.Tactic

open Finset InformationTheory

-- For four pairs carrying magnitudes three and seven on opposite sides,
-- the increase in the second moment of the total is twenty-eight, whatever the individual sizes.
example (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i) (b : Fin 4 → Bool)
    (p : (∑ i, if b i then d i else 0)=3) (q : (∑ i, if b i then 0 else d i)=7)
    (k : ℝ) (row : ∀ i : Fin 4, (∑ j : Fin 4, if i=j then (1:ℝ) else k)=0) :
    let V := fun (x : Fin 4 → ℝ) => ∑ i,∑ j,(if i=j then 1 else k)*(x i*x j)
    V (fun i => if b i then d i else -d i)-V d=28 := by
  intro V
  have h := ((balanced_pair_orientation_risk d hd k (by decide) row).2 b).2.1
  rw [p,q] at h
  exact h.trans (by norm_num)
