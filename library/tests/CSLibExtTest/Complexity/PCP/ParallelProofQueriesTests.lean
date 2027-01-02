/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.PCP.ParallelProofQueries

open ComplexityTheory.TupleProof LocalTestWanted Finset

namespace CSLibExtTest.Complexity.PCP.ParallelProofQueries

-- The three columns read left, right, and left again. Two tapes swap the roles of the bits.
private def parity : LocalTest Bool Bool Bool (Fin 3) where
  query := fun rj ↦ ![rj.1, !rj.1, rj.1] rj.2
  decision := fun r v ↦ (v 0 == v 2) && (v 1 == r)
private def honest (u : Fin 2 → Bool) : Fin 2 → Bool := u
private def coupled (u : Fin 2 → Bool) : Fin 2 → Bool := fun i ↦ u i != u 0
private def tapes : Fin 2 → Bool := ![false, true]

#guard (transcript parity coupled tapes).map (fun c ↦ (c.1 0, c.1 1)) =
  [(false, true), (true, false), (false, true)]
#guard (transcript parity coupled tapes).map (fun c ↦ (c.2 0, c.2 1)) =
  [(false, true), (false, true), (false, true)]
#guard decide ((repeated parity 2).passes coupled tapes)
#guard !decide ((repeated parity 2).passes honest tapes)
#guard ((univ : Finset (Fin 2 → Bool)).filter (fun r ↦ (repeated parity 2).passes coupled r)).card
  = 2
#guard ((univ : Finset (Fin 2 → Bool)).filter (fun r ↦ (repeated parity 2).passes honest r)).card
  = 0
#guard ((univ : Finset (Fin 2 → Bool)).filter
  (fun r ↦ (repeated parity 2).passes (fun _ _ ↦ false) r)).card = 1
#guard decide ((repeated parity 0).passes (fun _ i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))

example : (∃ p : Bool → Bool, ∀ r, parity.passes p r) ↔
    ∃ p : (Fin 2 → Bool) → Fin 2 → Bool, ∀ rs, (repeated parity 2).passes p rs :=
  perfect_iff (by decide) parity

-- Two accepting base tapes out of three: the lifted proof accepts exactly four ordered pairs,
-- including the two mixed pairs, so the count is not the base count.
private def twoOfThree : LocalTest Bool Bool (Fin 3) (Fin 1) where
  query := fun _ ↦ false
  decision := fun r _ ↦ r != 2
private def lift2 (u : Fin 2 → Bool) : Fin 2 → Bool := fun i ↦ id (u i)

#guard ((univ : Finset (Fin 3)).filter (fun r ↦ twoOfThree.passes id r)).card = 2
#guard ((univ : Finset (Fin 2 → Fin 3)).filter
  (fun rs ↦ (repeated twoOfThree 2).passes lift2 rs)).card = 4
#guard decide ((repeated twoOfThree 2).passes lift2 ![0, 1])
#guard decide ((repeated twoOfThree 2).passes lift2 ![1, 0])
#guard !decide ((repeated twoOfThree 2).passes lift2 ![0, 2])

example : ((univ : Finset (Fin 2 → Fin 3)).filter
    (fun rs ↦ (repeated twoOfThree 2).passes (fun u i ↦ id (u i)) rs)).card = 4 := by
  rw [(lifted_count 2 twoOfThree id).1]; decide

-- A rejecting row with zero query slots still rejects the repetition.
private def noQueries : LocalTest Bool Bool Bool (Fin 0) where
  query := fun rj ↦ Fin.elim0 rj.2
  decision := fun r _ ↦ r

#guard !decide (noQueries.passes id false)
#guard !decide ((repeated noQueries 2).passes (fun u ↦ u) ![true, false])
#guard decide ((repeated noQueries 2).passes (fun u ↦ u) ![true, true])

end CSLibExtTest.Complexity.PCP.ParallelProofQueries
