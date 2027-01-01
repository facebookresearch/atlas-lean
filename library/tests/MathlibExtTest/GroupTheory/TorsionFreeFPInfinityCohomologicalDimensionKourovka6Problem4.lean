/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeFPInfinityCohomologicalDimensionKourovka6Problem4
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.FiniteResolution
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InfiniteDimension
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.AbelianSubgroups
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.CubicalLowDegrees
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Fractions
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Pairing
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseCone
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseOrder
import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.UpperVertex

/-!
# Tests for the split group, square boundary, and pairing of cubes

These exercise right versus left fractions, a mixed-sign element of the embedded
rank-two group, and the four unmatched edges and squares in gap coordinates.
-/

open ThompsonPositive ThompsonPL ThompsonCubical

example : normalForm (gen 4 * gen 1 * gen 1) = [1, 1, 6] := rfl

example : ofPositive (gen 1 * gen 0) = splitGen 0 * splitGen 2 := by
  rw [slide (i := 0) (j := 1) (by decide), map_mul, ofPositive_gen, ofPositive_gen]

example : ¬ ∃ u v, splitGen 0 * (splitGen 1)⁻¹ = (ofPositive u)⁻¹ * ofPositive v :=
  split_zero_one_not_leftFraction

example : ¬ IsOfFinOrder (bump 0) := not_isOfFinOrder _ (bump_ne_one 0)

example : abelianMap 2 (fun i ↦ Multiplicative.ofAdd (if i = 0 then (2 : ℤ) else -1)) ≠
    abelianMap 2 (fun i ↦ Multiplicative.ofAdd (if i = 0 then (2 : ℤ) else 1)) := by
  intro e
  have h := congrFun (abelianMap_injective 2 e) 1
  change (-1 : ℤ) = 1 at h
  omega

example : boundaryOne (boundaryTwo (Finsupp.single ⟨(0, 1), by decide⟩ (ringGen 3))) = 0 :=
  DFunLike.congr_fun boundaryOne_comp_boundaryTwo _

example : ([0], [1], [1, 2], [1, 3]) =
    (indices 0 [0], indices 0 [1], indices 0 [1, 0], indices 0 [1, 1]) := rfl

example : ([ [0], [1], [1, 0], [1, 1] ] : List (List ℕ)).map pairing =
    List.replicate 4 Match.critical := rfl

example : indices 0 [0, 0, 2] = [0, 1, 4] ∧
    pairing [0, 0, 2] = .upper [2, 2] ∧ indices 0 [2, 2] = [2, 5] := by decide

example : pairing [1, 2] = .lower [1, 0, 0] ∧ indices 0 [1, 2] = [1, 4] := by decide

private def firstSquare : Label 2 := OrderEmbedding.ofStrictMono Fin.val fun _ _ h ↦ h

example : faceCoeff firstSquare 1 true = (splitGen 2)⁻¹ ∧
    faceLabel firstSquare 0 false 0 = 2 ∧ faceLabel firstSquare 0 true 0 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

example : boundary 0 (boundary 1 (Finsupp.single firstSquare (ringGen 7))) = 0 :=
  DFunLike.congr_fun (boundary_squared 0) _

example : gapFace false 0 [0, 0, 2] = [2, 2] ∧ gapFace true 0 [0, 0, 2] = [1, 2] ∧
    neutral [2, 2] < neutral [1, 2] ∧ morseRank [1, 2] < morseRank [2, 2] := by decide

example : ∃ v, gen 0 = gen 0 * v ∧ topWord [0, 2] v = topWord [2] (gen 0) :=
  extend_at_top (m := 0) (l := [2]) (u := gen 0) rfl (by decide)

example : Nat.card (Morse.Critical 0) = 1 ∧ Nat.card (Morse.Critical 2) = 2 :=
  ⟨Morse.critical_card_zero, Morse.critical_card_succ 1⟩

example : Module.Finite GroupRing (Morse.resolution.complex.X 2) := Morse.resolution_finite 2

example (c : Chains 2) (h : boundary 1 c = 0) : ∃ b, boundary 2 b = c := boundary_exact c h

example (c : Chains 2) : Morse.liftCore 2 (Morse.project 2 c) =
    c - boundary 2 (Morse.contraction 2 c) - Morse.contraction 1 (boundary 1 c) :=
  Morse.retract_succ c

example : ¬ CategoryTheory.HasProjectiveDimensionLT TrivialModule 2 := infinite_dimension 2

open MathlibExt.GroupTheory.TorsionFreeFPInfinityCohomologicalDimensionKourovka6Problem4Wanted in
example : ¬ torsionFreeFPInfinityFiniteCohomologicalDimension :=
  torsionFreeFPInfinityFiniteCohomologicalDimension_refuted
