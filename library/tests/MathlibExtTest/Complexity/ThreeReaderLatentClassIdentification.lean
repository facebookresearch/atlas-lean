/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeReaderLatentClassIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open BooleanCube

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (u v : Fin 3 → ℝ)
    (hu : ∀ i,u i∈Set.Icc (0:ℝ) 1) (hv : ∀ i,v i∈Set.Icc (0:ℝ) 1)
    (h0 : u 0<v 0) (h1 : u 1≠v 1) (h2 : u 2≠v 2) :
    let cond := fun (a : Fin 3 → ℝ) (x : BoolCube 3) => ∏ i,if x i then a i else 1-a i
    let W := fun x => (1-p)*cond u x+p*cond v x
    let mean := fun i => ∑ x,W x*(if x i then (1:ℝ) else 0)
    (∑ x,W x*((if x 1 then (1:ℝ) else 0)-mean 1)*((if x 2 then (1:ℝ) else 0)-mean 2))≠0 := by
  intro cond W mean
  have nz := (three_reader_latent_class_identification p hp u v hu hv h0 h1 h2).2.2.1
  simpa [cond,W,mean,mul_assoc] using nz
