/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Layers
public import CSLibExt.Complexity.NPComplete.HPFolding.Route
import Mathlib.Tactic

/-!
# Free intervals during a visit schedule
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

def load (b : ℕ) (xs : List Visit) : ℕ :=
  (xs.map fun e => if e.1 = b then e.2 + 2 else 0).sum

structure Slots where
  lo : ℕ → ℤ
  hi : ℕ → ℤ

def Slots.free (s : Slots) (n : ℕ) (y : ℤ) := ∃ i < n, s.lo i ≤ y ∧ y ≤ s.hi i

structure Sized (d : Data) (xs : List Visit) (s : Slots) : Prop where
  bound : ∀ b < d.bins, 0 ≤ s.lo b ∧ s.hi b ≤ edge d
  ordered : ∀ b c, b < c → c < d.bins → s.hi b < s.lo c
  exactSize : ∀ b < d.bins, s.hi b - s.lo b + 1 = (d.core : ℤ) + load b xs
  cost : ∀ b < d.bins, toll b xs ≤ d.scale * d.budget

structure State (d : Data) (xs : List Visit) (i : ℕ) (y : ℤ) (s : Slots) : Prop
    extends Sized d xs s where
  level : 0 ≤ y ∧ y ≤ edge d
  parity : y%2 = 0
  below : ∀ b < d.bins, b < i → s.hi b < y ∧ s.hi b%2 = 1 ∧ s.lo b%2 = 0
  above : ∀ b < d.bins, i ≤ b → y < s.lo b ∧ s.lo b%2 = 1 ∧ s.hi b%2 = 0

variable {d : Data} {xs : List Visit} {i j b w t : ℕ} {y : ℤ} {s : Slots}

theorem load_bound (b : ℕ) (xs : List Visit) : load b xs ≤ toll b xs + 2 * xs.length := by
  induction xs with
  | nil => simp [load,toll]
  | cons x xs ih =>
    simp only [load, toll, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

theorem Sized.cross (st : Sized d ((b,w)::xs) s) (hb : b < d.bins) :
    (d.core : ℤ) + 1 ≤ s.hi b - s.lo b - w ∧
    s.hi b - s.lo b - w ≤ (d.core : ℤ) + (d.scale * d.budget : ℕ) + 2*(xs.length+1 : ℕ) := by
  have he := st.exactSize _ hb
  have hp := st.cost _ hb
  have h := load_bound b xs
  simp only [load, toll, List.map_cons, List.sum_cons, ↓reduceIte] at he hp h
  omega

def Slots.reduce (s : Slots) (b : ℕ) (l r : ℤ) : Slots :=
  ⟨fun i => if i = b then l else s.lo i, fun i => if i = b then r else s.hi i⟩

theorem Sized.reduce {l r : ℤ} (st : Sized d ((b,w)::xs) s) (hl : s.lo b < l)
    (hr : r < s.hi b) (he : r - l = s.hi b - s.lo b - w - 2) :
    Sized d xs (s.reduce b l r) := by
  have shrink (i : ℕ) : s.lo i ≤ (s.reduce b l r).lo i ∧ (s.reduce b l r).hi i ≤ s.hi i := by
    simp only [Slots.reduce]; split_ifs <;> subst_vars <;> omega
  constructor
  · intro i hi
    exact ⟨(st.bound i hi).1.trans (shrink i).1, (shrink i).2.trans (st.bound i hi).2⟩
  · intro i j hij hj
    exact (shrink i).2.trans_lt ((st.ordered i j hij hj).trans_le (shrink j).1)
  · intro i hi
    have h := st.exactSize i hi
    simp only [Slots.reduce, load, List.map_cons, List.sum_cons] at h ⊢
    by_cases e : i = b
    · subst i; simp only [↓reduceIte] at h ⊢; omega
    · simp only [e, Ne.symm e, ↓reduceIte, zero_add] at h ⊢
      exact h
  · intro i hi
    have h := st.cost i hi
    simp only [toll, List.map_cons, List.sum_cons] at h ⊢
    omega

theorem Sized.free_reduce (st : Sized d ((b,w)::xs) s) (hb : b < d.bins)
    {l r : ℤ} (hl : s.lo b < l) (hr : r < s.hi b) (z : ℤ)
    (hz : (s.reduce b l r).free d.bins z) :
    s.free d.bins z ∧ (z < s.lo b ∨ (l ≤ z ∧ z ≤ r) ∨ s.hi b < z) := by
  obtain ⟨i, hi, h₁, h₂⟩ := hz
  simp only [Slots.reduce] at h₁ h₂
  refine ⟨⟨i,hi,?_⟩,?_⟩
  · by_cases e : i = b
    · subst i; simp only [↓reduceIte] at h₁ h₂; omega
    · simpa only [e, ↓reduceIte] using And.intro h₁ h₂
  · rcases lt_trichotomy i b with h | rfl | h
    · exact .inl (lt_of_le_of_lt (by simpa only [h.ne, ↓reduceIte] using h₂) (st.ordered _ _ h hb))
    · exact .inr (.inl (by simpa only [↓reduceIte] using And.intro h₁ h₂))
    · exact .inr (.inr (lt_of_lt_of_le (st.ordered _ _ h hi)
        (by simpa only [h.ne', ↓reduceIte] using h₁)))

theorem State.step (st : State d ((b, w) :: xs) i y s) (hb : b < d.bins) (hw : w % 2 = 0)
    (dir : (i = b ∧ j = b + 1) ∨ (i = b + 1 ∧ j = b))
    {p : List Bool} (ht : xs.length + 1 ≤ d.visits)
    (done : Filled d p t y (radius (xs.length + 1)) (s.free d.bins)) :
    ∃ s' y', State d xs j y' s' ∧
      Filled d (p ++ d.body (d.layer w t)) (t+1) y' (radius xs.length) (s'.free d.bins) := by
  have bounds := st.bound b hb
  have ⟨low,high⟩ := st.toSized.cross hb
  have hc : 2 ≤ d.core := by unfold Data.core; omega
  have other (v : ℤ) (h : s.free d.bins v) :
      (i = b → y < v → s.lo b ≤ v) ∧ (i = b+1 → v < y → v ≤ s.hi b) := by
    obtain ⟨k,hk,hl,hr⟩ := h
    constructor
    · intro e hv
      rcases lt_trichotomy k b with h | rfl | h
      · have := (st.below k hk (by omega)).1; omega
      · exact hl
      · have := st.ordered _ _ h hk; omega
    · intro e hv
      rcases lt_trichotomy k b with h | rfl | h
      · have := st.ordered _ _ h hb; omega
      · exact hr
      · have := (st.above k hk (by omega)).1; omega
  have ny : ¬s.free d.bins y := by
    rintro ⟨k,hk,h₁,h₂⟩
    rcases lt_or_ge k i with h | h
    · have := (st.below k hk h).1; omega
    · have := (st.above k hk h).1; omega
  rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨hy,h₁,h₂⟩ := st.above i hb le_rfl
    let l := s.lo i + w + 1
    let r := s.hi i - 1
    have hl : s.lo i < l := by unfold l; omega
    have hr : r < s.hi i := by unfold r; omega
    have free := st.toSized.free_reduce hb hl hr
    refine ⟨s.reduce i l r,s.hi i,⟨st.toSized.reduce hl hr (by unfold r l; omega),
      by omega,h₂,?_,?_⟩,?_⟩
    · intro b h k
      by_cases e : b = i
      · subst b; simp only [Slots.reduce,l,r,↓reduceIte]; omega
      · have := st.below b h (by omega)
        simp only [Slots.reduce,e,↓reduceIte]; omega
    · intro b h k
      have := st.above b h (by omega)
      have h' := st.ordered i b k h
      simp only [Slots.reduce, show b ≠ i by omega, ↓reduceIte]; omega
    · apply done.layer (a := s.lo i) (z := s.lo i + w) ht hw st.level st.parity (by omega)
        (by omega) h₁ h₂ (by unfold Span; omega) (by omega)
      · rw [abs_of_pos (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
      · exact fun a ha => ⟨i,hb,by unfold Span at ha; omega⟩
      · exact fun v hv => (free _ hv).1
      · intro v hv
        obtain ⟨hs,he⟩ := free v hv
        have h := (other v hs).1 rfl
        have h' : v ≠ y := fun e => ny (e ▸ hs)
        unfold Span; omega
      · intro v hv
        have := (free v hv).2
        unfold l r at this
        unfold Span; omega
  · obtain ⟨hy,h₁,h₂⟩ := st.below j hb (by omega)
    let l := s.lo j + 1
    let r := s.hi j - w - 1
    have hl : s.lo j < l := by unfold l; omega
    have hr : r < s.hi j := by unfold r; omega
    have free := st.toSized.free_reduce hb hl hr
    refine ⟨s.reduce j l r,s.lo j,⟨st.toSized.reduce hl hr (by unfold r l; omega),
      by omega,h₂,?_,?_⟩,?_⟩
    · intro b h k
      have := st.below b h (by omega)
      have h' := st.ordered b j k hb
      simp only [Slots.reduce, k.ne, ↓reduceIte]; omega
    · intro b h k
      by_cases e : b = j
      · subst b; simp only [Slots.reduce,l,r,↓reduceIte]; omega
      · have := st.above b h (by omega)
        simp only [Slots.reduce,e,↓reduceIte]; omega
    · apply done.layer (a := s.hi j) (z := s.hi j - w) ht hw st.level st.parity (by omega)
        (by omega) h₁ h₂ (by unfold Span; omega) (by omega)
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
      · exact fun a ha => ⟨j,hb,by unfold Span at ha; omega⟩
      · exact fun v hv => (free _ hv).1
      · intro v hv
        obtain ⟨hs,he⟩ := free v hv
        have h := (other v hs).2 rfl
        have h' : v ≠ y := fun e => ny (e ▸ hs)
        unfold Span; omega
      · intro v hv
        have := (free v hv).2
        unfold l r at this
        unfold Span; omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
