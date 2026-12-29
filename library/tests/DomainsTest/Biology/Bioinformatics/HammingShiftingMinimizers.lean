/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.HammingShiftingMinimizers
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-! # Tests for Hamming-shifting edges and minimizer buckets -/

open Domains.Biology.Bioinformatics.HammingShiftingMinimizers

private def x (i : Fin 5) : Fin 4 := if i = 0 then 0 else 1
private def y (i : Fin 5) : Fin 4 := if i = 0 then 3 else 1
private def encode (k : ℕ) : (Fin k → Fin 4) ↪ List (Fin 4) :=
  ⟨List.ofFn, List.ofFn_injective⟩

-- One substitution, weighted three for compression. The two copies of x are one vertex.
example : shiftDistance x y 0 = 1 ∧ compressionWeight x y 0 = 3 := by decide

private def reads : Multiset (Fin 5 → Fin 4) := {x, x, y}
private def vx : {r // r ∈ reads} := ⟨x, by simp [reads]⟩
private def vy : {r // r ∈ reads} := ⟨y, by simp [reads]⟩

example : (hammingShiftingGraph reads 1).Adj vx vy := by
  refine ⟨?_, 0, Or.inl ?_⟩
  · intro h
    have := congrArg (fun v : {r // r ∈ reads} => v.val 0) h
    exact (by decide : x 0 ≠ y 0) this
  · decide

example : ¬(hammingShiftingGraph reads 1).Adj vx vx :=
  (hammingShiftingGraph reads 1).loopless.irrefl _

-- A nonzero offset can be strictly cheaper than the unshifted alignment.
private def alternating (i : Fin 4) : Bool := i.val % 2 == 0
example : shiftDistance alternating (fun i => !(alternating i)) 0 = 4 ∧
    shiftDistance alternating (fun i => !(alternating i)) 1 = 1 := by decide

-- ACCCC and TCCCC share a length-three word, but neither extreme for any of three widths.
private def extremaMiss (k : ℕ) (hk : k ≤ 5) : Prop :=
  bucketKey (encode k) (Equiv.refl _) hk x ≠ bucketKey (encode k) (Equiv.refl _) hk y ∧
  bucketKey (U := (List (Fin 4))ᵒᵈ) (encode k) (Equiv.refl _) hk x ≠
    bucketKey (U := (List (Fin 4))ᵒᵈ) (encode k) (Equiv.refl _) hk y

example : [1, 1, 1] ∈ readKeys (encode 3) x ∩ readKeys (encode 3) y := by decide
example : extremaMiss 1 (by decide) ∧ extremaMiss 2 (by decide) ∧ extremaMiss 3 (by decide) := by
  unfold extremaMiss
  decide

-- Four aligned single letters survive, but only two windows of width three survive.
example : (matchingStarts x y 0 1).card = 4 ∧ (matchingStarts x y 0 3).card = 2 := by decide

-- A shared random order is not two independent choices of a minimum. These two reads have
-- two distinct letters each and one common letter: the collision probability is 1/3, not 1/4.
private def letterCode : (Fin 1 → Fin 3) ↪ Fin 3 :=
  ⟨fun f => f 0, fun _ _ h => funext fun i => by simpa only [Subsingleton.elim i 0] using h⟩

private def ab (i : Fin 2) : Fin 3 := if i = 0 then 0 else 1
private def ac (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

example [MeasurableSpace (Equiv.Perm (Fin 3))] [MeasurableSingletonClass (Equiv.Perm (Fin 3))] :
    ProbabilityTheory.uniformOn Set.univ {π | bucketKey letterCode π (by decide) ab =
      bucketKey letterCode π (by decide) ac} = (1 : ENNReal) / 3 := by
  rw [uniform_shared_minimizer]
  rw [show (readKeys letterCode ab ∩ readKeys letterCode ac).card = 1 by decide,
    show (readKeys letterCode ab ∪ readKeys letterCode ac).card = 3 by decide]
  norm_num

-- Uniform order on the same two keys always collides. For AC and CA the best alignment is
-- shifted by one, so only one of the two positions is an aligned unchanged width-one word.
private def ca (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0

example : shiftDistance ac ca 0 = 2 ∧ shiftDistance ac ca 1 = 1 := by decide

example [MeasurableSpace (Equiv.Perm (Fin 3))] [MeasurableSingletonClass (Equiv.Perm (Fin 3))] :
    ProbabilityTheory.uniformOn Set.univ {π | bucketKey letterCode π (by decide) ac =
      bucketKey letterCode π (by decide) ca} = 1 ∧ alignedFraction ac ca 1 1 ^ 2 = 1 / 4 := by
  constructor
  · rw [uniform_shared_minimizer]
    rw [show (readKeys letterCode ac ∩ readKeys letterCode ca).card = 2 by decide,
      show (readKeys letterCode ac ∪ readKeys letterCode ca).card = 2 by decide,
      ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]
  · unfold alignedFraction
    rw [show (matchingStarts ac ca 1 1).card = 1 by decide]
    norm_num

-- Both orientations and all qualifying offsets are visible on the graph. With AA as reference,
-- AC can be described by one substitution (weight 3) or by an offset only (weight 1).
private def aa : Fin 2 → Fin 3 := fun _ => 0
private def pair : Multiset (Fin 2 → Fin 3) := {aa, aa, ac}
private def va : {r // r ∈ pair} := ⟨aa, by simp [pair]⟩
private def vc : {r // r ∈ pair} := ⟨ac, by simp [pair]⟩
private theorem pair_edge : (hammingShiftingGraph pair 1).Adj va vc := by
  refine ⟨?_, 0, Or.inl ?_⟩
  · intro h
    exact (by decide : aa 1 ≠ ac 1) (congrArg (fun v : {r // r ∈ pair} => v.val 1) h)
  · decide

example : (hammingShiftingGraph pair 1).multiplicity va = 2 ∧
    alignmentLabel aa ac 0 ∈ (hammingShiftingGraph pair 1).labels va vc ∧
    alignmentLabel aa ac 1 ∈ (hammingShiftingGraph pair 1).labels va vc ∧
    (alignmentLabel aa ac 0).substitutions = {(1, 0, 2)} ∧
    (alignmentLabel aa ac 1).removed = [0] ∧ (alignmentLabel aa ac 1).appended = [2] ∧
    (alignmentLabel aa ac 0).weight = 3 ∧ (alignmentLabel aa ac 1).weight = 1 ∧
    (hammingShiftingGraph pair 1).edgeWeight va vc pair_edge = 1 := by decide

-- Independent rounds with minimum hit probability 0.15 give more than 0.961 after 20 rounds.
example : (961 / 1000 : ℝ) < 1 - (1 - 15 / 100) ^ 20 := by norm_num
