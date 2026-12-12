/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InterleavedErasureReplicas
import Mathlib.Tactic

open Finset InformationTheory

-- For a stationary homogeneous two-state Markov erasure chain with `0 < p, r < 1`, across four
-- units of time, two gaps of two strictly beat gaps of one and three.
example (p r : ℝ) (hp : p∈Set.Ioo 0 1) (hr : r∈Set.Ioo 0 1) :
    let w := fun d : ℕ => p+(1-p)*r^d
    p*(w 2*w 2)<p*(w 1*w 3) := by
  intro w
  let a : Fin 2 → ℕ := ![2,2]
  let b : Fin 2 → ℕ := ![1,3]
  have h := (interleaved_erasure_replicas p r hp hr).2 2 2 a b
    (by intro i; fin_cases i <;> decide) (by decide)
  have ne : ¬∀ i,b i=2 ∨ b i=2+1 := by intro all; have := all 0; norm_num [b] at this
  have strict := lt_of_le_of_ne h.1 (fun eq => ne (h.2.mp eq))
  simpa [a,b,w,Fin.prod_univ_two] using strict
