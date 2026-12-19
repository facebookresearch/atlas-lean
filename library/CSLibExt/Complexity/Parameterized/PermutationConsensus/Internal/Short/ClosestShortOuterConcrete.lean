/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterDFS
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortRadius

@[expose] public section

/-! # The outer short-block DFS with its concrete radius checker -/

namespace Cslib.Complexity.ClosestShortOuter

open Turing MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch (permWord permWord_perm)
open PermutationConsensus.ClosestSearch.ShortLocalTrace

set_option autoImplicit false

/- The checked inner radius machine meets the outer classifier's two semantic premises. -/
theorem concrete_correct (n d : ℕ) : Correct ClosestShortRadius.inner n d where
  domain x y := ⟨n, permWord_perm x, permWord_perm y⟩
  radius x y := (ClosestShortRadius.radius_eq_source x y d).symm

/- Uniform time envelope for every inner check in one outer search. -/
noncomputable def innerBound (W d : ℕ) : ℕ :=
  ClosestShortRadius.cubicCoeff * (2 * W + d + 1) ^ 3 * visitCap d

/- Each typed row has the same wire length, making the inner clock uniform over all nodes. -/
theorem concrete_inner_le {n d : ℕ} (base a b : Equiv.Perm (Fin n)) :
    ClosestShortRadius.inner.cost (permWord a) (permWord b) d ≤
      innerBound (bitEncode (permWord base)).length d := by
  change ClosestShortRadius.cost (permWord a) (permWord b) d ≤ _
  refine (Nat.mul_le_mul_right _
    (ClosestShortRadius.poly_le_cubic _ (by unfold ClosestShortRadius.wireSize; omega))).trans_eq ?_
  rw [ClosestShortRadius.wireSize, permWord_bitLength_eq a base, permWord_bitLength_eq b base]
  unfold innerBound
  ring

/- Use the actual finite local classifier with the actual finite radius subroutine. -/
noncomputable abbrev concrete := component ClosestShortRadius.inner

/- A prepared canonical root executes the concrete two-level short-block search and returns
exactly the pinned acceptance bit. Root preparation is not part of this run. -/
theorem concrete_root_run (x : List ℕ) (xs : List (List ℕ)) (d : ℕ)
    (valid : PermutationConsensus.wellFormed (x :: xs) = true) :
    let startWord := rootWord x xs d
    let W := (bitEncode x).length
    let R := (bitEncode (x :: xs)).length
    RunLe concrete.machine.m
      (concrete.haltTime startWord.length (payloadBound W R d) (frameBound W R d)
        (localBound W R x.length d (x :: xs).length (innerBound W d)) (visitCap d))
      (initList concrete.machine startWord)
      (haltList concrete.machine [PermutationConsensus.accepts (.moves .shortBlock) .closest none
        (x :: xs, d)]) := by
  obtain ⟨first, rest, hm, _⟩ := exists_canonical_short_solver x xs d valid
  have he : permWord first = x := (List.cons.inj hm).1
  apply canonical_root_run ClosestShortRadius.inner x xs d _ valid (concrete_correct _ _)
  intro a b
  calc
    _ ≤ innerBound (bitEncode (permWord first)).length d := concrete_inner_le first a b
    _ = _ := congrArg (fun z : List ℕ => innerBound (bitEncode z).length d) he

end Cslib.Complexity.ClosestShortOuter
