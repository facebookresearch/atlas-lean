/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Slabs

/-!
# Integer coordinates allowed for the strip drawing

A rail changes at a marked site. The mark disables the horizontal through edge and
permits a short vertical bar in its place. At the two ends, outside the strip array,
the centres of successive caps on one side are 24 units apart.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Slabs

abbrev Marks := ℤ → ℤ → Prop

def wall (n : ℕ) : ℤ := 4 * (n : ℤ) + 2

def centre (n : ℕ) (x y : ℤ) := x = -1 ∧ y % 24 = 12 ∨ x = wall n + 1 ∧ y % 24 = 0

def actual (n : ℕ) (p : Pt) :=
  if 0 ≤ p.1 ∧ p.1 ≤ wall n then (p.1 % 2 = 0 ↔ p.2 % 3 = 0) else p.2 % 12 = 0

def node (s : Marks) (p : Pt) :=
  (p.1 % 2 = 0 → p.2 % 3 = 0) ∧ (p.1 % 2 = 1 → p.2 % 3 = 0 → ¬s p.1 p.2)

def bar (s : Marks) (a b : Pt) := a.1 = b.1 ∧
  ((a.1 % 2 = 0 ∧ a.2 % 3 = 0 ∧ b.2 = a.2 + 3) ∨
   (a.1 % 2 = 1 ∧ a.2 % 3 = 2 ∧ b.2 = a.2 + 2 ∧ s a.1 (a.2 + 1)))

def innerRay (s : Marks) (a b : Pt) :=
  a.2 % 3 = 0 ∧ a.2 - 2 ≤ b.2 ∧ b.2 ≤ a.2 + 2 ∧
    (b.2 = a.2 + 2 → s b.1 a.2) ∧ (b.2 = a.2 - 2 → ¬s b.1 (a.2 - 3))

def outerRay (n : ℕ) (a b : Pt) :=
  ∃ h, centre n b.1 h ∧
    ((a.1 = -2 ∨ a.1 = wall n + 2) ∧ a.2 = h ∧ h - 6 ≤ b.2 ∧ b.2 ≤ h + 6 ∨
      (a.1 = 0 ∨ a.1 = wall n) ∧
        (a.2 = h - 12 ∧ h - 6 ≤ b.2 ∧ b.2 ≤ h ∨ a.2 = h + 12 ∧ h ≤ b.2 ∧ b.2 ≤ h + 6))

def ray (n : ℕ) (s : Marks) (a b : Pt) :=
  a.1 % 2 = 0 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧
  (if 0 ≤ b.1 ∧ b.1 ≤ wall n then innerRay s a b else outerRay n a b)

def owns (n : ℕ) (p a b : Pt) :=
  if 0 ≤ p.1 ∧ p.1 ≤ wall n then
    p.1 % 2 = 1 ∧ p.2 % 3 = 0 ∧ a = (p.1 - 1, p.2) ∧ b = (p.1 + 1, p.2)
  else
    centre n p.1 b.2 ∧ (a.1 = 0 ∨ a.1 = wall n) ∧ (a.1 = p.1 + 1 ∨ a.1 = p.1 - 1) ∧
      2 * p.1 = a.1 + b.1 ∧
      2 * p.2 = a.2 + b.2 ∧ (p.2 = b.2 - 6 ∨ p.2 = b.2 + 6)

variable {s : Marks} {n : ℕ} {a b c d : Pt}

private theorem ordered_inner (h : innerRay s a b) (h' : innerRay s c d) (hbd : b.1 = d.1)
    (hy : a.2 < c.2) : b.2 ≤ d.2 := by
  unfold innerRay at *
  by_contra! he
  have h₁ := h.2.2.2.1 (by omega)
  have h₂ := h'.2.2.2.2 (by omega)
  rw [← hbd, show c.2 - 3 = a.2 by omega] at h₂
  contradiction

private theorem ordered_outer (h : outerRay n a b) (h' : outerRay n c d)
    (hac : a.1 = c.1) (hbd : b.1 = d.1) (hy : a.2 < c.2) : b.2 ≤ d.2 := by
  obtain ⟨y, he, h⟩ := h
  obtain ⟨z, hf, h'⟩ := h'
  have hw : 0 < wall n := by unfold wall; omega
  unfold centre at he hf
  have hmid : y = z ∨ y + 24 ≤ z ∨ z + 24 ≤ y := by omega
  omega

def layout (n : ℕ) (s : Marks) : Layout where
  node := node s
  bar := bar s
  ray := ray n s
  actual := actual n
  owns := owns n
  bar_spec := by intro a b h; unfold bar at h; omega
  clear := by
    intro a b z h hz hx hy hy'
    unfold bar at h
    unfold node at hz
    by_cases e : z.2 = a.2
    · exact .inl (Prod.ext hx e)
    by_cases f : z.2 = b.2
    · exact .inr (Prod.ext (by omega) f)
    rcases h.2 with h₁ | h₁
    · have := hz.1 (by omega); omega
    · have := hz.2 (by omega) (by omega)
      rw [hx, show z.2 = a.2 + 1 by omega] at this
      exact (this h₁.2.2.2).elim
  ray_spec := fun _ _ h => ⟨h.1, h.2.1⟩
  ordered := by
    intro a b c d h h' hx hy ht
    have h₁ := h.2.2
    have h₂ := h'.2.2
    rw [← hy] at h₂
    split at h₁
    · rw [ite_eq_left (by assumption)] at h₂
      exact ordered_inner h₁ h₂ hy ht
    · rw [ite_eq_right (by assumption)] at h₂
      exact ordered_outer h₁ h₂ hx hy ht
  reserved := by
    intro u a b h
    unfold actual owns at *
    split at h
    · rename_i he
      rw [ite_eq_left he]; omega
    · rename_i he
      rw [ite_eq_right he]
      unfold centre at h
      omega
  unique := by
    intro u a b c d h h'
    unfold owns at *
    have hw : 0 < wall n := by unfold wall; omega
    split at h
    · rename_i he
      rw [ite_eq_left he] at h'
      exact .inl ⟨h.2.2.1.trans h'.2.2.1.symm, h.2.2.2.trans h'.2.2.2.symm⟩
    · rename_i he
      rw [ite_eq_right he] at h'
      unfold centre at h h'
      have hac : a.1 = c.1 := by omega
      have heq : b.2 = d.2 := by omega
      exact .inl ⟨Prod.ext hac (by omega), Prod.ext (by omega) heq⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Slabs
