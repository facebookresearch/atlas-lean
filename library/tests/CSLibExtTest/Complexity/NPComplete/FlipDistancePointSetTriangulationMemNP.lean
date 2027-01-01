/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationMemNP

/-!
# FLIP DISTANCE OF POINT-SET TRIANGULATIONS belongs to NP: tests

Test the decoded check on a square, on instances with zero and two points, and on malformed
instances and invalid walks. Test decoding the instance and certificate together, including a
repeated edge whose second endpoint has two different encodings.

For the square at `k = 1`, some polynomial-time NP verifier accepts a witness within its
polynomial length bound. The same verifier rejects every witness within that bound for the
pentagon below at `k = 1` and for the empty input.
-/

namespace CSLibExtTest.Complexity.NPComplete.FlipDistancePointSetTriangulationMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
open Cslib.Complexity.PolynomialEncoding

-- The theorem, in the form stated for the problem.
example : flipDistancePointSetTriangulationDec ∈ Cslib.Complexity.NP :=
  flipDistancePointSetTriangulation_mem_NP

-- 4-point convex square `(0,0), (2,0), (2,2), (0,2)`: diagonal `0-2` flips to `1-3` in 1 step.
private abbrev sqPts : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (0, 0)), ((2, 0), (0, 0)), ((2, 0), (2, 0)), ((0, 0), (2, 0))]

private abbrev sqE₁ : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
private abbrev sqE₂ : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)]

private abbrev sqInst : FlipDistancePointSetTriangulationInstance := (4, sqPts, sqE₁, sqE₂, 1)
private abbrev sqCert : Certificate := ([0, 1, 2, 3], [sqE₁, sqE₂])

example : check sqInst sqCert = true := by decide

-- Decode the pair as in `mem_NP_of_polyRaw`.
private def checkPair (x : List Bool) : Bool :=
  (bitDecode (α := FlipDistancePointSetTriangulationInstance × Certificate) x).elim false
    fun z => check z.1 z.2

example : checkPair (bitEncode (sqInst, sqCert)) = true := by
  rw [checkPair, bitDecode_bitEncode]
  decide

private theorem sq_accepted : flipDistancePointSetTriangulationDec (bitEncode sqInst) = true := by
  have h := check_sound (i := sqInst) (W := sqCert) (by decide)
  simp [flipDistancePointSetTriangulationDec, bitDecode_bitEncode, h]

-- Degenerate `n = 0` and `n = 2` yes-instances pass both directly and after decoding.
private abbrev inst0 : FlipDistancePointSetTriangulationInstance := (0, [], [], [], 1)
private abbrev cert0 : Certificate := ([], [[]])

example : check inst0 cert0 = true := by decide

example : checkPair (bitEncode (inst0, cert0)) = true := by
  rw [checkPair, bitDecode_bitEncode]
  decide

private abbrev inst2 : FlipDistancePointSetTriangulationInstance :=
  (2, [((0, 0), (0, 0)), ((1, 0), (0, 0))], [(0, 1)], [(1, 0)], 1)
private abbrev cert2 : Certificate := ([0, 1], [[(0, 1)]])

example : check inst2 cert2 = true := by decide

example : checkPair (bitEncode (inst2, cert2)) = true := by
  rw [checkPair, bitDecode_bitEncode]
  decide

-- Negative checks: `k = 0`, collinear points, duplicate points, duplicate or reversed edges,
-- non-maximal graph, crossing graph, wrong vertex list, over-budget walk, and non-flip step.
example : check (4, sqPts, sqE₁, sqE₂, 0) sqCert = false := by decide

example : check (3, [((0, 0), (0, 0)), ((1, 0), (1, 0)), ((2, 0), (2, 0))],
    [(0, 1), (1, 2), (0, 2)], [(0, 1), (1, 2), (0, 2)], 1)
    ([0, 1, 2], [[(0, 1), (1, 2), (0, 2)]]) = false := by decide

example : check (3, [((0, 0), (0, 0)), ((0, 0), (0, 0)), ((1, 0), (0, 0))],
    [(0, 1), (1, 2), (0, 2)], [(0, 1), (1, 2), (0, 2)], 1)
    ([0, 1, 2], [[(0, 1), (1, 2), (0, 2)]]) = false := by decide

example : check (4, sqPts, (2, 0) :: sqE₁, sqE₂, 1) sqCert = false := by decide

example : check sqInst ([0, 1, 2, 3], [[(0, 1), (1, 2), (2, 3), (3, 0)], sqE₂]) = false := by
  decide

example : check sqInst ([0, 1, 2, 3], [sqE₁, (1, 3) :: sqE₁, sqE₂]) = false := by decide

example : check sqInst ([0, 1, 2, 2], [sqE₁, sqE₂]) = false := by decide

example : check sqInst ([0, 1, 2, 3], [sqE₁, sqE₂, sqE₁, sqE₂]) = false := by decide

example : check (4, sqPts, sqE₁, sqE₁, 1) ([0, 1, 2, 3], [sqE₁, sqE₁]) = false := by decide

-- Non-canonical duplicate edge encoding: `(0, 2)` encoded twice, with canonical `[false, true]`
-- and non-canonical `[false]` for `2`, is rejected after decoding.
private def rawDupEdges : List Bool :=
  bitEncode ([(0, 1), (1, 2), (2, 3), (3, 0)] : List (ℕ × ℕ)) ++
    delimit (delimit [] ++ [false, true]) ++ delimit (delimit [] ++ [false])

private theorem decode_rawDupEdges :
    bitDecode (α := List (ℕ × ℕ)) rawDupEdges =
      some [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 2)] := by
  decide +kernel

private def rawDupInst : List Bool :=
  delimit (encodeNat 4) ++ delimit (bitEncode sqPts) ++ delimit rawDupEdges ++
    delimit (bitEncode sqE₂) ++ encodeNat 1

private theorem decode_pair_delimit {α β : Type}
    [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β}
    (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p', r') => match bitDecode (α := α) p', bitDecode (α := β) r' with
      | some a', some b' => some (a', b')
      | _, _ => none) = _
  simp [undelimit_delimit, hp, hr]

private theorem decode_rawDupInst :
    bitDecode (α := FlipDistancePointSetTriangulationInstance) rawDupInst =
      some (4, sqPts, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 2)], sqE₂, 1) := by
  have h1 : bitDecode (α := List (ℕ × ℕ) × ℕ) (delimit (bitEncode sqE₂) ++ encodeNat 1) =
      some (sqE₂, 1) :=
    decode_pair_delimit (bitDecode_bitEncode sqE₂) (bitDecode_bitEncode 1)
  have h2 := decode_pair_delimit decode_rawDupEdges h1
  have h3 := decode_pair_delimit (bitDecode_bitEncode sqPts) h2
  have h4 := decode_pair_delimit (bitDecode_bitEncode 4) h3
  have hraw : rawDupInst = delimit (encodeNat 4) ++
      (delimit (bitEncode sqPts) ++
        (delimit rawDupEdges ++ (delimit (bitEncode sqE₂) ++ encodeNat 1))) := by
    simp [rawDupInst, List.append_assoc]
  rwa [hraw]

example : checkPair (delimit rawDupInst ++ bitEncode sqCert) = false := by
  rw [checkPair, decode_pair_delimit decode_rawDupInst (bitDecode_bitEncode _)]
  decide

-- Well-formed 5-point pentagon no-instance at `k = 1`: `T₁` has diagonals `{0-2, 0-3}` while `T₂`
-- has diagonals `{1-3, 1-4}`, so at least 2 flips are required.
private abbrev pentPts : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (0, 0)), ((4, 0), (0, 0)), ((5, 0), (3, 0)), ((2, 0), (5, 0)), ((0, 1), (3, 0))]

private abbrev pentE₁ : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (0, 3)]
private abbrev pentE₂ : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 3), (1, 4)]

private abbrev pentNo : FlipDistancePointSetTriangulationInstance :=
  (5, pentPts, pentE₁, pentE₂, 1)

private theorem pentNo_rejected :
    flipDistancePointSetTriangulationDec (bitEncode pentNo) = false := by
  have hnf : ¬ FlipDistancePointSetTriangulationFeasible pentNo := by
    rintro ⟨p, hlen⟩
    have h02 : (T₁ pentNo).Adj 0 2 := by simp [T₁, Cslib.Complexity.Karp.edgeGraph]
    have h03 : (T₁ pentNo).Adj 0 3 := by simp [T₁, Cslib.Complexity.Karp.edgeGraph]
    have hn02 : ¬ (T₂ pentNo).Adj 0 2 := by simp [T₂, Cslib.Complexity.Karp.edgeGraph]
    have hn03 : ¬ (T₂ pentNo).Adj 0 3 := by simp [T₂, Cslib.Complexity.Karp.edgeGraph]
    have hwalk_no : ∀ {A B : SimpleGraph (Fin 5)} (w : (flipGraph pentNo).Walk A B),
        w.length ≤ 1 → A.Adj 0 2 → A.Adj 0 3 → ¬ B.Adj 0 2 → ¬ B.Adj 0 3 → False := by
      intro A B w hw ha1 ha2 hnb1 hnb2
      cases w with
      | nil => exact hnb1 ha1
      | cons hadj q =>
        cases q with
        | nil =>
          rcases hadj.2 with ⟨_, _, ⟨e, _, f, _, hset⟩⟩ | ⟨_, _, ⟨e, _, f, _, hset⟩⟩
          · by_cases he : s((0 : Fin 5), 2) = e
            · have hne : s((0 : Fin 5), 3) ≠ e := by rw [← he]; decide
              have hmem : s((0 : Fin 5), 3) ∈ B.edgeSet := by
                rw [hset]; exact Set.mem_insert_of_mem f ⟨ha2, hne⟩
              exact hnb2 hmem
            · have hmem : s((0 : Fin 5), 2) ∈ B.edgeSet := by
                rw [hset]; exact Set.mem_insert_of_mem f ⟨ha1, he⟩
              exact hnb1 hmem
          · have h1 : s((0 : Fin 5), 2) ∈ A.edgeSet := ha1
            have h2 : s((0 : Fin 5), 3) ∈ A.edgeSet := ha2
            rw [hset] at h1 h2
            rcases h1 with hf1 | ⟨h1', _⟩
            · rcases h2 with hf2 | ⟨h2', _⟩
              · have : s((0 : Fin 5), 2) = s((0 : Fin 5), 3) := hf1.trans hf2.symm
                exact absurd this (by decide)
              · exact hnb2 h2'
            · exact hnb1 h1'
        | cons _ _ => simp at hw
    exact hwalk_no p hlen h02 h03 hn02 hn03
  simp [flipDistancePointSetTriangulationDec, bitDecode_bitEncode, hnf]

-- The NP verifier accepts some short certificate for `sqInst` and rejects every short certificate
-- for `pentNo` and for the empty malformed bitstring `[]`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sqInst).length ∧
      R (bitEncode sqInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode pentNo).length →
      R (bitEncode pentNo, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length → R ([], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := flipDistancePointSetTriangulation_mem_NP
  refine ⟨p, R, hR, (h _).mp sq_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode pentNo, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [pentNo_rejected] at ha
      contradiction
  · cases hr : R ([], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      have hnone : bitDecode (α := FlipDistancePointSetTriangulationInstance) [] = none := by decide
      simp [flipDistancePointSetTriangulationDec, hnone] at ha

end CSLibExtTest.Complexity.NPComplete.FlipDistancePointSetTriangulationMemNP
