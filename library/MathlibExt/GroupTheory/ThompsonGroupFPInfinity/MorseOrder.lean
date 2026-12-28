/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Pairing
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Descent order for the cubical pairing

Order lower cells first by the largest leaf index and then by the length of
the initial run of unit gaps. Deleting the pivot without shifting can make
the run longer, but decreases the largest index. A shifted face that has the
same largest index and is not the pivot must shorten the initial run.
-/

@[expose] public section

namespace ThompsonCubical

/-- Number of initial gaps that equal one. -/
def neutral : List ℕ → ℕ
  | 1 :: l => 1 + neutral l
  | _ => 0

/-- One more than the last leaf index for a nonempty cell, and zero for the empty cell. -/
def height (l : List ℕ) : ℕ := l.sum + l.length

/-- The inverse-complex face in gap coordinates. A zero face shifts later indices up one,
whereas a one face just deletes a label. A position outside the list leaves it unchanged. -/
def gapFace (a : Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, [_] => []
  | 0, i :: j :: l => (i + j + (if a then 1 else 2)) :: l
  | k + 1, i :: l => i :: gapFace a k l

private inductive Pivot : List ℕ → List ℕ → Prop
  | base (j : ℕ) (l : List ℕ) : Pivot (0 :: j :: l) ((j + 2) :: l)
  | keep {u d} (h : Pivot u d) : Pivot (1 :: u) (1 :: d)

private theorem pivot_of_upper {u d : List ℕ} (h : pairing u = .upper d) : Pivot u d := by
  induction u generalizing d with
  | nil => simp [pairing] at h
  | cons i u ih =>
    match i with
    | 0 =>
      cases u with
      | nil => simp [pairing] at h
      | cons j l => obtain rfl := Match.upper.inj h; exact .base j l
    | 1 =>
      cases e : pairing u with
      | critical | lower _ => simp [pairing, e, Match.consOne] at h
      | upper v =>
        obtain rfl := Match.upper.inj (by simpa only [pairing, e, Match.consOne] using h)
        exact .keep (ih e)
    | j + 2 => simp [pairing] at h

private theorem height_cons (i : ℕ) (u : List ℕ) : height (i :: u) = height u + (i + 1) := by
  simp only [height, List.sum_cons, List.length_cons]; omega

private theorem pivot_height {u d : List ℕ} (p : Pivot u d) : height d = height u + 1 := by
  induction p <;> simp_all only [height_cons]
  omega

private theorem face_height (a : Bool) (k : ℕ) (u : List ℕ) :
    height (gapFace a k u) ≤ height u + (if a then 0 else 1) := by
  induction k generalizing u with
  | zero =>
    match u with
    | [] | [_] | _ :: _ :: _ =>
      cases a <;> simp only [gapFace, height_cons, Bool.false_eq_true, ite_false, ite_true] <;>
        omega
  | succ k ih =>
    cases u with
    | nil => simp [gapFace]
    | cons i u =>
      rw [gapFace, height_cons, height_cons]
      have h := ih u
      omega

/-- The lexicographic rank used for cancellation of matched lower cells. -/
def morseRank (l : List ℕ) : ℕ ×ₗ ℕ := toLex (height l, neutral l)

/-- The rank order is well-founded, including across different dimensions. -/
theorem morseRank_wellFounded : WellFounded (fun u d ↦ morseRank u < morseRank d) :=
  InvImage.wf morseRank wellFounded_lt

private theorem rank_lt {l d : List ℕ} : morseRank l < morseRank d ↔
    height l < height d ∨ height l = height d ∧ neutral l < neutral d := Prod.lex_def

private theorem shifted_decreases {u d : List ℕ} (p : Pivot u d) (k : ℕ) (h : k ≠ neutral u)
    {t : List ℕ} (hl : pairing (gapFace false k u) = .lower t) :
    morseRank (gapFace false k u) < morseRank d := by
  induction p generalizing k t with
  | base j l =>
    cases k with
    | zero => exact False.elim (h rfl)
    | succ k =>
      rw [gapFace] at hl
      cases e : gapFace false k (j :: l) <;> simp [e, pairing] at hl
  | @keep u d p ih =>
    cases k with
    | zero =>
      have hb := face_height false 0 (1 :: u)
      have he := pivot_height (Pivot.keep p)
      apply rank_lt.mpr
      cases u with
      | nil => cases p
      | cons j l =>
        have hr : neutral (gapFace false 0 (1 :: j :: l)) = 0 := by
          change neutral ((1 + j + 2) :: l) = 0
          have e : 1 + j + 2 = (1 + j) + 2 := rfl
          rw [e]; rfl
        rw [hr, show neutral (1 :: d) = 1 + neutral d from rfl]
        simp only [Bool.false_eq_true, ite_false] at hb
        omega
    | succ k =>
      have hk : k ≠ neutral u := by
        change k + 1 ≠ 1 + neutral u at h
        omega
      obtain ⟨v, hv⟩ : ∃ v, pairing (gapFace false k u) = .lower v := by
        cases e : pairing (gapFace false k u) with
        | critical | upper _ => simp [gapFace, pairing, e, Match.consOne] at hl
        | lower v => exact ⟨v, rfl⟩
      have e := rank_lt.mp (ih k hk hv)
      apply rank_lt.mpr
      simp only [gapFace, height_cons, neutral]
      omega

/-- Every lower face other than the pivot is strictly earlier than the matched partner. -/
theorem nonpivot_decreases {u d t : List ℕ} (hu : pairing u = .upper d) (k : ℕ) (a : Bool)
    (hp : a = true ∨ k ≠ neutral u) (hl : pairing (gapFace a k u) = .lower t) :
    morseRank (gapFace a k u) < morseRank d := by
  have p := pivot_of_upper hu
  cases a with
  | false => exact shifted_decreases p k (hp.resolve_left (by decide)) hl
  | true =>
    apply rank_lt.mpr
    left
    have h := face_height true k u
    have he := pivot_height p
    simp only [ite_true, Nat.add_zero] at h
    omega

/-- The matched partner is the shifted face at the first non-neutral gap. -/
theorem pivot_face {u d : List ℕ} (h : pairing u = .upper d) : gapFace false (neutral u) u = d := by
  have p := pivot_of_upper h
  clear h
  induction p with
  | base j l => simp [neutral, gapFace]
  | keep p ih => simpa only [neutral, Nat.one_add, gapFace, List.cons.injEq, true_and] using ih

/-- A matched upper cell has one extra direction, and its pivot index is valid. -/
theorem upper_length {u d : List ℕ} (h : pairing u = .upper d) :
    u.length = d.length + 1 ∧ neutral u < u.length := by
  have p := pivot_of_upper h
  clear h
  induction p with
  | base j l => simp [neutral]
  | keep p ih => simp only [List.length_cons, neutral]; omega

end ThompsonCubical
