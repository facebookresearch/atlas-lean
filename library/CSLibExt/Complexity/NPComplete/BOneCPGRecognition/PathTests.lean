/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs

/-!
# Boolean tests for paths with at most one bend

`meets` decides whether two paths have a common grid point (`meets_iff`), `isPath` whether a triple
of points is a path with at most one bend (`isPath_iff`), and `fine` is a sufficient test for two
paths to have no common interior point (`inter_interiorPoints_of_fine`). Moving both paths by the
same vector (`shift`) changes neither `meets` nor `fine`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

open CliqueBOneVPG (BendPath legPoints pathPoints)
open PartitionIntoCliquesBZeroCPG (double)

/- The two legs have a common point. -/
def legsMeet (q r s t : ℕ × ℕ) : Bool :=
  Nat.ble (max (min q.1 r.1) (min s.1 t.1)) (min (max q.1 r.1) (max s.1 t.1)) &&
    Nat.ble (max (min q.2 r.2) (min s.2 t.2)) (min (max q.2 r.2) (max s.2 t.2))

/- The point `(x, y)` is an end of the path. -/
def isEnd (P : BendPath) (x y : ℕ) : Bool :=
  (Nat.beq P.1.1 x && Nat.beq P.1.2 y) || (Nat.beq P.2.2.1 x && Nat.beq P.2.2.2 y)

/- The two legs have no common point, or exactly one, which is an end of `P` or `Q`. -/
def legsFine (P Q : BendPath) (q r s t : ℕ × ℕ) : Bool :=
  !legsMeet q r s t ||
    (Nat.beq (max (min q.1 r.1) (min s.1 t.1)) (min (max q.1 r.1) (max s.1 t.1)) &&
      Nat.beq (max (min q.2 r.2) (min s.2 t.2)) (min (max q.2 r.2) (max s.2 t.2)) &&
      (isEnd P (max (min q.1 r.1) (min s.1 t.1)) (max (min q.2 r.2) (min s.2 t.2)) ||
        isEnd Q (max (min q.1 r.1) (min s.1 t.1)) (max (min q.2 r.2) (min s.2 t.2))))

/- The two paths have a common grid point. -/
def meets (P Q : BendPath) : Bool :=
  legsMeet P.1 P.2.1 Q.1 Q.2.1 || legsMeet P.1 P.2.1 Q.2.1 Q.2.2 ||
    legsMeet P.2.1 P.2.2 Q.1 Q.2.1 || legsMeet P.2.1 P.2.2 Q.2.1 Q.2.2

/- Every two legs of the paths have at most one common point, which is an end of a path. -/
def fine (P Q : BendPath) : Bool :=
  legsFine P Q P.1 P.2.1 Q.1 Q.2.1 && legsFine P Q P.1 P.2.1 Q.2.1 Q.2.2 &&
    legsFine P Q P.2.1 P.2.2 Q.1 Q.2.1 && legsFine P Q P.2.1 P.2.2 Q.2.1 Q.2.2

/- The path is a grid path with at most one bend and distinct ends. -/
def isPath (P : BendPath) : Bool :=
  !(Nat.beq P.1.1 P.2.2.1 && Nat.beq P.1.2 P.2.2.2) &&
    ((Nat.beq P.1.2 P.2.1.2 && Nat.beq P.2.1.1 P.2.2.1) ||
      (Nat.beq P.1.1 P.2.1.1 && Nat.beq P.2.1.2 P.2.2.2))

private theorem legsMeet_iff (q r s t : ℕ × ℕ) :
    legsMeet q r s t = true ↔ (legPoints q r ∩ legPoints s t).Nonempty := by
  simp only [legsMeet, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(max (min q.1 r.1) (min s.1 t.1), max (min q.2 r.2) (min s.2 t.2)), ?_, ?_⟩ <;>
      simp only [legPoints, Set.mem_ofPred_eq] <;> omega
  · rintro ⟨z, h1, h2⟩
    simp only [legPoints, Set.mem_ofPred_eq] at h1 h2
    omega

theorem meets_iff (P Q : BendPath) :
    meets P Q = true ↔ (pathPoints P ∩ pathPoints Q).Nonempty := by
  simp only [meets, Bool.or_eq_true, legsMeet_iff, pathPoints, Set.union_inter_distrib_right,
    Set.inter_union_distrib_left, Set.union_nonempty]
  tauto

theorem isPath_iff (P : BendPath) : isPath P = true ↔ IsOneBendPath P := by
  simp only [isPath, IsOneBendPath, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.beq_eq, ne_eq, Prod.ext_iff]

theorem isEnd_iff (P : BendPath) (x y : ℕ) :
    isEnd P x y = true ↔ P.1 = (x, y) ∨ P.2.2 = (x, y) := by
  simp [isEnd, Prod.ext_iff]

private theorem bounds_double {a b c d z : ℕ} (h1 : min (2 * a) (2 * b) ≤ z)
    (h2 : z ≤ max (2 * a) (2 * b)) (h3 : min (2 * c) (2 * d) ≤ z) (h4 : z ≤ max (2 * c) (2 * d)) :
    2 * max (min a b) (min c d) ≤ z ∧ z ≤ 2 * min (max a b) (max c d) := by
  omega

private theorem eq_double_of_mem {P Q : BendPath} {q r s t : ℕ × ℕ}
    (h : legsFine P Q q r s t = true) {z : ℕ × ℕ} (h1 : z ∈ legPoints (double q) (double r))
    (h2 : z ∈ legPoints (double s) (double t)) :
    z = double P.1 ∨ z = double P.2.2 ∨ z = double Q.1 ∨ z = double Q.2.2 := by
  simp only [legPoints, double, Set.mem_ofPred_eq] at h1 h2
  obtain ⟨x1, x2⟩ := bounds_double h1.1 h1.2.1 h2.1 h2.2.1
  obtain ⟨y1, y2⟩ := bounds_double h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
  clear h1 h2
  simp only [legsFine, legsMeet, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.beq_eq,
    isEnd_iff, ← Bool.not_eq_true, Nat.ble_eq] at h
  generalize max (min q.1 r.1) (min s.1 t.1) = a, min (max q.1 r.1) (max s.1 t.1) = b,
    max (min q.2 r.2) (min s.2 t.2) = c, min (max q.2 r.2) (max s.2 t.2) = d at *
  rcases h with h | ⟨⟨h3, h4⟩, h⟩
  · omega
  · have hz : z = double (a, c) := by
      refine Prod.ext ?_ ?_ <;> simp only [double] <;> omega
    rcases h with (h | h) | h | h
    · exact Or.inl (h ▸ hz)
    · exact Or.inr (Or.inl (h ▸ hz))
    · exact Or.inr (Or.inr (Or.inl (h ▸ hz)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ hz)))

theorem inter_interiorPoints_of_fine {P Q : BendPath} (h : fine P Q = true) :
    interiorPoints P ∩ interiorPoints Q = ∅ := by
  simp only [fine, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨hP, hP'⟩, hQ, hQ'⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hP' hQ'
  have : z = double P.1 ∨ z = double P.2.2 ∨ z = double Q.1 ∨ z = double Q.2.2 := by
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ
    · exact eq_double_of_mem h1 hP hQ
    · exact eq_double_of_mem h2 hP hQ
    · exact eq_double_of_mem h3 hP hQ
    · exact eq_double_of_mem h4 hP hQ
  tauto

/- Two paths whose only common point is an end of one of them pass the test `fine`. -/
theorem fine_of_unique {P Q : BendPath} {p : ℕ × ℕ}
    (hp : p = P.1 ∨ p = P.2.2 ∨ p = Q.1 ∨ p = Q.2.2)
    (h : ∀ z, z ∈ pathPoints P → z ∈ pathPoints Q → z = p) : fine P Q = true := by
  have key : ∀ q r s t : ℕ × ℕ, (∀ z ∈ legPoints q r, z ∈ pathPoints P) →
      (∀ z ∈ legPoints s t, z ∈ pathPoints Q) → legsFine P Q q r s t = true := by
    intro q r s t h1 h2
    cases hm : legsMeet q r s t with
    | false => simp [legsFine, hm]
    | true =>
      have hm' := hm
      simp only [legsMeet, Bool.and_eq_true, Nat.ble_eq] at hm'
      have a1 := h (max (min q.1 r.1) (min s.1 t.1), max (min q.2 r.2) (min s.2 t.2))
        (h1 _ (by simp only [legPoints, Set.mem_ofPred_eq]; omega))
        (h2 _ (by simp only [legPoints, Set.mem_ofPred_eq]; omega))
      have a2 := h (min (max q.1 r.1) (max s.1 t.1), min (max q.2 r.2) (max s.2 t.2))
        (h1 _ (by simp only [legPoints, Set.mem_ofPred_eq]; omega))
        (h2 _ (by simp only [legPoints, Set.mem_ofPred_eq]; omega))
      have a3 := a1.trans a2.symm
      simp only [Prod.mk.injEq] at a3
      simp only [legsFine, hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq,
        Bool.or_eq_true, isEnd_iff]
      refine ⟨a3, ?_⟩
      rw [a1]
      tauto
  simp only [fine, Bool.and_eq_true]
  exact ⟨⟨⟨key _ _ _ _ (fun z => Or.inl) (fun z => Or.inl),
    key _ _ _ _ (fun z => Or.inl) (fun z => Or.inr)⟩,
    key _ _ _ _ (fun z => Or.inr) (fun z => Or.inl)⟩,
    key _ _ _ _ (fun z => Or.inr) (fun z => Or.inr)⟩

/-! ### Translations -/

/- The path moved by the vector `s`. -/
def shift (s : ℕ × ℕ) (P : BendPath) : BendPath :=
  ((P.1.1 + s.1, P.1.2 + s.2), (P.2.1.1 + s.1, P.2.1.2 + s.2), (P.2.2.1 + s.1, P.2.2.2 + s.2))

theorem mem_pathPoints_shift (s : ℕ × ℕ) (P : BendPath) (z : ℕ × ℕ) :
    z ∈ pathPoints (shift s P) ↔ s.1 ≤ z.1 ∧ s.2 ≤ z.2 ∧ (z.1 - s.1, z.2 - s.2) ∈ pathPoints P := by
  simp only [shift, pathPoints, legPoints, Set.mem_union, Set.mem_ofPred_eq]
  omega

theorem isOneBendPath_shift (s : ℕ × ℕ) {P : BendPath} (h : IsOneBendPath P) :
    IsOneBendPath (shift s P) := by
  unfold IsOneBendPath at h ⊢
  simp only [shift, ne_eq, Prod.ext_iff] at h ⊢
  omega

private theorem beq_add_right (a b c : ℕ) : Nat.beq (a + c) (b + c) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, Nat.add_right_cancel_iff]

private theorem ble_add_right (a b c : ℕ) : Nat.ble (a + c) (b + c) = Nat.ble a b := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq, Nat.add_le_add_iff_right]

theorem meets_shift (s : ℕ × ℕ) (P Q : BendPath) : meets (shift s P) (shift s Q) = meets P Q := by
  simp only [meets, legsMeet, shift, Nat.add_min_add_right, Nat.add_max_add_right, ble_add_right]

theorem fine_shift (s : ℕ × ℕ) (P Q : BendPath) : fine (shift s P) (shift s Q) = fine P Q := by
  simp only [fine, legsFine, legsMeet, isEnd, shift, Nat.add_min_add_right, Nat.add_max_add_right,
    ble_add_right, beq_add_right]

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
