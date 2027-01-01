/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Board
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# Building the board in polynomial time

`boardCap P a T m` is `board a T m` with every run length cut at `P`; it equals `board a T m` once
`P` bounds all run lengths, and it is computed in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

/- `List.replicate` with the count cut at `P`. -/
def repC (P k c : ℕ) : List ℕ := List.replicate (min k P) c

/- `alt` with the height cut at `P`. -/
def altC (P x y h : ℕ) : List ℕ := alt x y (min h P)

def gadgetLeftC (P t Φ m : ℕ) : List ℕ :=
  repC P (m + 5) 1 ++ repC P (Φ + 1) 0 ++ altC P 1 0 (2 * Φ + 1) ++ repC P (4 * Φ + 2 * m + 6) 0 ++
    [1] ++ repC P (4 * t + Φ + 1) 0

def gadgetRightC (P t' Φ m : ℕ) : List ℕ :=
  repC P 3 1 ++ repC P (4 * Φ + 2) 0 ++ altC P 1 0 (2 * Φ + 2 * m + 5) ++ repC P (Φ + m + 3) 0 ++
    [1] ++ repC P (4 * t' + Φ + 1) 0

def leftColC (P : ℕ) (a : List ℕ) (T m : ℕ) : List ℕ :=
  altC P 0 1 (2 * m) ++ altC P 0 1 (8 * a.sum) ++
    repC P (4 * a.sum + a.length + margin a.sum m + 2) 0 ++
    (List.range m).flatMap fun j => gadgetLeftC P ((j + 1) * T) (margin a.sum m) m

def rightColC (P : ℕ) (a : List ℕ) (T m : ℕ) : List ℕ :=
  altC P 1 0 (2 * m) ++ repC P (8 * a.sum) 0 ++ [0] ++
    (a.flatMap fun x => repC P (4 * x) 1 ++ [0]) ++ repC P (4 * T + margin a.sum m + 1) 0 ++
    (List.range m).flatMap fun j =>
      gadgetRightC P (if j + 1 < m then (j + 2) * T else 0) (margin a.sum m) m

/- The cut board. -/
def boardCap (P : ℕ) (a : List ℕ) (T m : ℕ) : List (List ℕ) := [leftColC P a T m, rightColC P a T m]

theorem repC_eq {P k : ℕ} (c : ℕ) (h : k ≤ P) : repC P k c = List.replicate k c := by
  rw [repC, min_eq_left h]

theorem altC_eq {P h : ℕ} (x y : ℕ) (hh : h ≤ P) : altC P x y h = alt x y h := by
  rw [altC, min_eq_left hh]

theorem leftColC_eq {P : ℕ} {a : List ℕ} {T m : ℕ}
    (hP : 5 * margin a.sum m + 4 * ((m + 1) * T) + 12 * a.sum + a.length + 8 * m + 16 ≤ P) :
    leftColC P a T m = leftCol a T m := by
  have hj' : ∀ j < m, (j + 1) * T ≤ (m + 1) * T := fun j hj => Nat.mul_le_mul_right _ (by omega)
  simp only [leftColC, leftCol]
  rw [altC_eq _ _ (by omega), altC_eq _ _ (by omega), repC_eq _ (by omega)]
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  have := hj' j (List.mem_range.1 hj)
  simp only [gadgetLeftC, gadgetLeft]
  rw [repC_eq _ (by omega), repC_eq _ (by omega), altC_eq _ _ (by omega), repC_eq _ (by omega),
    repC_eq _ (by omega)]

theorem rightColC_eq {P : ℕ} {a : List ℕ} {T m : ℕ}
    (hP : 5 * margin a.sum m + 4 * ((m + 1) * T) + 12 * a.sum + a.length + 8 * m + 16 ≤ P) :
    rightColC P a T m = rightCol a T m := by
  have hx : ∀ x ∈ a, 4 * x ≤ P := fun x hx => by
    have := List.le_sum_of_mem hx
    omega
  have hj : ∀ j < m, (j + 2) * T ≤ (m + 1) * T := fun j hj => Nat.mul_le_mul_right _ (by omega)
  have hT : T ≤ (m + 1) * T := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : (a.flatMap fun x => repC P (4 * x) 1 ++ [0]) =
      a.flatMap fun x => List.replicate (4 * x) 1 ++ [0] :=
    List.flatMap_congr fun x hx' => by rw [repC_eq _ (hx x hx')]
  have h2 : ((List.range m).flatMap fun j =>
      gadgetRightC P (if j + 1 < m then (j + 2) * T else 0) (margin a.sum m) m) =
      (List.range m).flatMap fun j =>
        gadgetRight (if j + 1 < m then (j + 2) * T else 0) (margin a.sum m) m := by
    refine List.flatMap_congr fun j hjm => ?_
    have e1 := hj j (List.mem_range.1 hjm)
    simp only [gadgetRightC, gadgetRight]
    rw [repC_eq _ (by omega), repC_eq _ (by omega), altC_eq _ _ (by omega), repC_eq _ (by omega),
      repC_eq _ (by split_ifs <;> omega)]
  simp only [rightColC, rightCol]
  rw [altC_eq _ _ (by omega), repC_eq _ (by omega), repC_eq _ (by omega), h1, h2]

/- Once `P` bounds the run lengths, the cut board is the board. -/
theorem boardCap_eq {P : ℕ} {a : List ℕ} {T m : ℕ}
    (hP : 5 * margin a.sum m + 4 * ((m + 1) * T) + 12 * a.sum + a.length + 8 * m + 16 ≤ P) :
    boardCap P a T m = board a T m := by
  rw [boardCap, board, leftColC_eq hP, rightColC_eq hP]

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
