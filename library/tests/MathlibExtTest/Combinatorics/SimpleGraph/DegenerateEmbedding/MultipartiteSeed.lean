/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.MultipartiteSeed

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset

example {I X : Type*} (G : SimpleGraph X) (z : I → Fin 0 → X) : seedWeight G z = 1 := by
  have h : Cross G z := fun _ _ _ b => Fin.elim0 b
  simp [seedWeight, h]

example (G : SimpleGraph (Fin 5)) (x : Fin 5) :
    seedWeight G (fun (_ : Bool) (_ : Fin 2) => x) = 0 := by
  have h : ¬Cross G (fun (_ : Bool) (_ : Fin 2) => x) :=
    fun h => G.loopless.irrefl x (h false true (by decide) 0 0)
  simp [seedWeight, h]
