/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.GapLabels

/-!
# Compatibility of the face and matching coordinates

Deleting a label adds the two adjacent gaps plus one. If the remaining
suffix is shifted up as well, the new gap gains another one.
-/

public section

namespace ThompsonCubical

private def deleteRaw (a : Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, _ :: l => l.map (fun j ↦ j + if a then 0 else 1)
  | k + 1, i :: l => i :: deleteRaw a k l

private theorem indices_add (b t : ℕ) (l : List ℕ) :
    indices (b + t) l = (indices b l).map (· + t) := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    simp only [indices, List.map_cons, List.cons.injEq]
    exact ⟨by omega, by rw [← ih]; congr 1; omega⟩

private theorem indices_face (b : ℕ) (l : List ℕ) (k : ℕ) (a : Bool) :
    indices b (gapFace a k l) = deleteRaw a k (indices b l) := by
  induction k generalizing l b with
  | zero =>
    match l with
    | [] | [_] => rfl
    | i :: j :: l =>
      simp only [gapFace, indices, deleteRaw, List.map_cons, List.cons.injEq]
      rw [← indices_add]
      cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        exact ⟨by omega, congrArg (indices · l) (by omega)⟩
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons i l => simp only [gapFace, indices, deleteRaw, ih]

private theorem list_faceRaw {n : ℕ} (f : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (a : Bool) :
    List.ofFn (fun r ↦ f (k.succAbove r) + if a = false ∧ k.val ≤ r.val then 1 else 0) =
      deleteRaw a k.val (List.ofFn f) := by
  induction n with
  | zero =>
    have h : k = 0 := Fin.ext (by omega)
    subst k
    rw [List.ofFn_succ (f := f)]; rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [List.ofFn_succ (f := f)]
      simp only [Fin.val_zero, deleteRaw, Fin.zero_succAbove, Nat.zero_le, and_true, List.map_ofFn]
      cases a <;> rfl
    · rw [List.ofFn_succ (f := f), Fin.val_succ, deleteRaw, ← ih (fun r ↦ f r.succ) j]
      rw [List.ofFn_succ]
      have hn : ¬j.val + 1 ≤ 0 := by omega
      simp only [Fin.succ_succAbove_zero, Fin.val_zero, Fin.val_succ, hn,
        and_false, ite_false, Nat.add_zero, List.cons.injEq, true_and]
      apply congrArg List.ofFn
      funext r
      rw [Fin.succ_succAbove_succ]
      simp only [Nat.succ_le_succ_iff]

/-- The gap face is the gap list of the corresponding face in the free chain complex. -/
theorem gapList_face {n : ℕ} (σ : Label (n + 1)) (k : Fin (n + 1)) (a : Bool) :
    gapList (faceLabel σ k a) = gapFace a k.val (gapList σ) := by
  apply indices_injective 0
  rw [indices_gapList, indices_face, indices_gapList]
  exact list_faceRaw σ k a

end ThompsonCubical
