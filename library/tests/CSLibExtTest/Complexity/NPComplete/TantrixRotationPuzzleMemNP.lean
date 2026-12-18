/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleMemNP

/-!
# TANTRIX ROTATION PUZZLE NP membership tests

The tests decide two adjacent tiles that can be matched, three mutually adjacent tiles that
cannot, and two raw inputs that write the coordinate `2` in two ways (`[false]` and
`[false, true]`): two tiles on one position, which is malformed, and two neighbouring tiles,
which can be matched. They extract the verifier that NP membership provides on each.
-/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

-- The verifier and the polynomial that NP membership provides accept exactly the yes-instances.
private theorem verifier_iff :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ x, tantrixRotationPuzzleDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  tantrixRotationPuzzle_mem_NP

-- Two equal tiles at `(0, 0)` and `(1, 1)`, facing across edge `0`.
private def facing : TantrixRotationPuzzleInstance :=
  [((0, 0), [0, 0, 1, 1, 2, 2]), ((1, 1), [0, 0, 1, 1, 2, 2])]

-- Turning the second tile by three steps matches the shared edge.
private theorem facing_accepted : tantrixRotationPuzzleDec (bitEncode facing) = true := by
  have hw : WellFormed facing := by unfold facing WellFormed IsTantrixTile; decide
  have hf : TantrixRotationPuzzleFeasible facing := ⟨fun j => if j = 1 then 3 else 0, by decide⟩
  simp [tantrixRotationPuzzleDec, bitDecode_bitEncode, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode facing).length ∧
        R (bitEncode facing, w) = true := by
  obtain ⟨p, R, hR, h⟩ := verifier_iff
  exact ⟨p, R, hR, (h _).mp facing_accepted⟩

-- Three mutually adjacent tiles at `(0, 0)`, `(1, 1)` and `(1, 0)`.
private def corner : TantrixRotationPuzzleInstance :=
  [((0, 0), [0, 0, 1, 1, 2, 2]), ((1, 1), [0, 0, 2, 2, 3, 3]), ((1, 0), [1, 1, 2, 3, 2, 3])]

-- No rotations of the three tiles match all three shared edges.
private theorem corner_rejected : tantrixRotationPuzzleDec (bitEncode corner) = false := by
  have hn : ¬ TantrixRotationPuzzleFeasible corner := by
    rintro ⟨rot, h⟩
    have c0 := h 0 (by decide) 1 (by decide) 0 (by decide) (by decide) (by decide)
    have c1 := h 0 (by decide) 2 (by decide) 1 (by decide) (by decide) (by decide)
    have c2 := h 1 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide)
    simp only [corner, colorAt, List.getD_cons_zero, List.getD_cons_succ] at c0 c1 c2
    have hm (r e : ℕ) : (e + r) % 6 = (e + r % 6) % 6 := by omega
    rw [hm (rot 0), hm (rot 1)] at c0
    rw [hm (rot 0), hm (rot 2)] at c1
    rw [hm (rot 1), hm (rot 2)] at c2
    have key : ∀ a b c : Fin 6,
        ¬ ([0, 0, 1, 1, 2, 2].getD ((0 + (a : ℕ)) % 6) 0 =
            [0, 0, 2, 2, 3, 3].getD ((3 + (b : ℕ)) % 6) 0 ∧
          [0, 0, 1, 1, 2, 2].getD ((1 + (a : ℕ)) % 6) 0 =
            [1, 1, 2, 3, 2, 3].getD ((4 + (c : ℕ)) % 6) 0 ∧
          [0, 0, 2, 2, 3, 3].getD ((2 + (b : ℕ)) % 6) 0 =
            [1, 1, 2, 3, 2, 3].getD ((5 + (c : ℕ)) % 6) 0) := by
      decide
    exact key ⟨rot 0 % 6, Nat.mod_lt _ (by decide)⟩ ⟨rot 1 % 6, Nat.mod_lt _ (by decide)⟩
      ⟨rot 2 % 6, Nat.mod_lt _ (by decide)⟩ ⟨c0, c1, c2⟩
  simp [tantrixRotationPuzzleDec, bitDecode_bitEncode, hn]

-- Every short certificate is rejected on a no-instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode corner).length →
        R (bitEncode corner, w) = false := by
  obtain ⟨p, R, hR, h⟩ := verifier_iff
  refine ⟨p, R, hR, fun w hw => ?_⟩
  cases hr : R (bitEncode corner, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [corner_rejected] at ha
    contradiction

-- A raw tile at the position whose coordinates have the raw payloads `X` and `Y`, with the
-- colors `0, 0, 1, 1, 2, 2`.
private def rawTile (X Y : List Bool) : List Bool :=
  delimit (delimit (delimit X ++ Y) ++ bitEncode ([0, 0, 1, 1, 2, 2] : List ℕ))

-- Two tiles at `(2, 0)`: the first writes `2` as `[false]`, the second as `[false, true]`.
private def stacked : List Bool := rawTile [false] [] ++ rawTile [false, true] []

private theorem stacked_decode :
    bitDecode (α := TantrixRotationPuzzleInstance) stacked =
      some [((2, 0), [0, 0, 1, 1, 2, 2]), ((2, 0), [0, 0, 1, 1, 2, 2])] := by
  decide

-- The two tiles share a position, so the instance is malformed.
private theorem stacked_rejected : tantrixRotationPuzzleDec stacked = false := by
  have hn : ¬ WellFormed [((2, 0), [0, 0, 1, 1, 2, 2]), ((2, 0), [0, 0, 1, 1, 2, 2])] := by
    unfold WellFormed IsTantrixTile
    decide
  simp [tantrixRotationPuzzleDec, stacked_decode, hn]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval stacked.length → R (stacked, w) = false := by
  obtain ⟨p, R, hR, h⟩ := verifier_iff
  refine ⟨p, R, hR, fun w hw => ?_⟩
  cases hr : R (stacked, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [stacked_rejected] at ha
    contradiction

-- Tiles at `(2, 0)` and `(2, 1)`, facing across edge `5`: the first writes `2` as `[false]`, the
-- second as `[false, true]`.
private def neighbours : List Bool := rawTile [false] [] ++ rawTile [false, true] [true]

private theorem neighbours_decode :
    bitDecode (α := TantrixRotationPuzzleInstance) neighbours =
      some [((2, 0), [0, 0, 1, 1, 2, 2]), ((2, 1), [0, 0, 1, 1, 2, 2])] := by
  decide

-- Turning the second tile by three steps matches the shared edge.
private theorem neighbours_accepted : tantrixRotationPuzzleDec neighbours = true := by
  have hw : WellFormed [((2, 0), [0, 0, 1, 1, 2, 2]), ((2, 1), [0, 0, 1, 1, 2, 2])] := by
    unfold WellFormed IsTantrixTile
    decide
  have hf : TantrixRotationPuzzleFeasible
      [((2, 0), [0, 0, 1, 1, 2, 2]), ((2, 1), [0, 0, 1, 1, 2, 2])] :=
    ⟨fun j => if j = 1 then 3 else 0, by decide⟩
  simp [tantrixRotationPuzzleDec, neighbours_decode, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval neighbours.length ∧ R (neighbours, w) = true := by
  obtain ⟨p, R, hR, h⟩ := verifier_iff
  exact ⟨p, R, hR, (h _).mp neighbours_accepted⟩

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleMemNP
