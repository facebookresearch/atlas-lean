/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.SetFamily.IncidenceCopyLift

open Finset Combinatorics.IncidenceCopies

-- Both indexed sets contain both elements. Independent copy labels can preserve both overlaps,
-- just one, or neither; the individual set sizes never shrink.
private def sets (_ : Bool) : Finset Bool := univ
private def onePair : Finset (Bool × Bool) := {(false,true)}
private def overlap (c : Bool × Bool → Fin 2) := (lift sets c false ∩ lift sets c true).card

#guard overlap (fun _ ↦ 0) = 2
#guard overlap (fun z ↦ if z.1 then 1 else 0) = 0
#guard overlap (fun z ↦ if z.1 && z.2 then 1 else 0) = 1
#guard (lift sets (fun z ↦ if z.1 then (1 : Fin 2) else 0) false).card = 2
#guard (∑ c : Bool × Bool → Fin 2, overlap c) = 16
#guard (univ.filter (fun c : Bool × Bool → Fin 2 ↦ overlap c = 0)).card = 4

example : ∃ c : Bool × Bool → Fin 2, (∀ i, (lift sets c i).card = (sets i).card) ∧
    2 * (∑ p ∈ onePair, (lift sets c p.1 ∩ lift sets c p.2).card) ≤ ∑ i, (sets i).card :=
  exists_thinning sets onePair (by decide) 1 (by decide) (by decide)
