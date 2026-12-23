/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HedonicCoreStablePartitionMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# CORE STABLE PARTITION EXISTENCE NP membership tests

The tests decide a game whose grand coalition is core stable, the same game with its number of
players written in a noncanonical binary form, and a game whose only player does not list its
singleton, and they extract the verifier that NP membership provides: it accepts a short
certificate for each yes-instance and rejects every short certificate for the malformed game.

The two-player game and its core-stability proof, and the malformed one-player game and its
rejection, are adapted from the tests of
`CSLibExtTest.Complexity.NPComplete.HedonicCoreStablePartitionDefs`; the proofs that read the
decision on an encoding, and the extraction of the verifier, are adapted from the tests of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HedonicCoreStablePartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition

-- Two players who both rank `{0, 1}` first (rank `0`) and their singleton second (rank `1`).
private abbrev grandGame : HedonicCoreStablePartitionInstance :=
  (2, [[([0, 1], 0), ([0], 1)], [([0, 1], 0), ([1], 1)]])

-- The grand coalition `{0, 1}` is core stable: no member prefers any coalition to it.
private theorem grandGame_yes :
    WellFormed grandGame ∧ HedonicCoreStablePartitionFeasible grandGame := by
  refine ⟨by unfold WellFormed listing; decide,
    Finpartition.indiscrete (Finset.univ_nonempty.ne_empty), ?_⟩
  intro S hS
  obtain ⟨p, hp⟩ := hS
  refine ⟨p, hp, ?_⟩
  rw [Finpartition.part_eq_of_mem _ (by simp) (Finset.mem_univ p)]
  rintro ⟨c, -, -, hall⟩
  have hgrand : ([0, 1] : List ℕ).toFinset =
      (Finset.univ : Finset (Fin grandGame.1)).image Fin.val := by decide
  rcases p with ⟨_ | _ | n, hn⟩
  · exact absurd (hall ([0, 1], 0) (by simp [listing]) hgrand) (by simp)
  · exact absurd (hall ([0, 1], 0) (by simp [listing]) hgrand) (by simp)
  · exact absurd hn (by simp)

private theorem grandGame_accepted :
    hedonicCoreStablePartitionDec (bitEncode grandGame) = true := by
  classical
  simp only [hedonicCoreStablePartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact grandGame_yes

-- The number of players `2` written as the noncanonical payload `[false]`, which also decodes to
-- `2`.
private def grandGameRaw : List Bool :=
  delimit [false] ++ bitEncode grandGame.2

private theorem grandGameRaw_decode :
    bitDecode (α := HedonicCoreStablePartitionInstance) grandGameRaw = some grandGame := by
  rw [grandGameRaw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit]
  simp only [Option.bind_some, bitDecode_bitEncode, Option.map_some]
  rfl

private theorem grandGameRaw_accepted : hedonicCoreStablePartitionDec grandGameRaw = true := by
  classical
  simp only [hedonicCoreStablePartitionDec, grandGameRaw_decode, decide_eq_true_eq]
  exact grandGame_yes

-- One player who lists no coalition, so not its own singleton either.
private abbrev lonelyGame : HedonicCoreStablePartitionInstance := (1, [[]])

private theorem lonelyGame_rejected :
    hedonicCoreStablePartitionDec (bitEncode lonelyGame) = false := by
  classical
  simp only [hedonicCoreStablePartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  obtain ⟨-, -, c, hc, -⟩ := h 0 (by decide)
  simp [listing] at hc

/-- The verifier that NP membership provides accepts a short certificate for the game and for its
noncanonical encoding, and rejects every short certificate for the malformed game. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode grandGame).length ∧
      R (bitEncode grandGame, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval grandGameRaw.length ∧ R (grandGameRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode lonelyGame).length →
      R (bitEncode lonelyGame, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hedonicCoreStablePartition_mem_NP
  refine ⟨p, R, hR, (h _).mp grandGame_accepted, (h _).mp grandGameRaw_accepted,
    fun w hw => ?_⟩
  cases hr : R (bitEncode lonelyGame, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [lonelyGame_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.HedonicCoreStablePartitionMemNP
