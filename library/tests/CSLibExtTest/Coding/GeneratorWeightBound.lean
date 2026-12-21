/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.GeneratorWeightBound

open Cslib.CodingTheory.LinearCode Finset

-- The two rows repeat their respective bits three times on disjoint triples.
example : ∃ G : Matrix (Fin 2) (Fin 2 × Fin 3) (ZMod 2), Function.Injective (encode G) ∧
    (ofGenerator G).minDist = 3 ∧ #{ij : Fin 2 × (Fin 2 × Fin 3) | G ij.1 ij.2 ≠ 0} = 6 :=
  exists_generator_weight_eq 2 3 (by decide) (by decide)

-- A redundant zero row must not be counted as a message dimension.
example : let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := fun i _ ↦ if i = 0 then 1 else 0
    (#{ij : Fin 2 × Fin 3 | G ij.1 ij.2 ≠ 0} = 3) ∧ ¬ Function.Injective (encode G) := by
  decide +kernel
