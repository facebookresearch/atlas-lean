/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Draw
import Mathlib.Tactic

/-!
# Exterior paths of prescribed length between two rows
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

def Blank : Area := fun _ _ => False

def Bar (a b y : ℤ) : Area := fun i j => a ≤ i ∧ i ≤ b ∧ j = y

def Post (x a b : ℤ) : Area := fun i j => i = x ∧ a ≤ j ∧ j ≤ b

def Span (a b y : ℤ) : Prop := (a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a)

def Arc (a b r d : ℤ) : Area := fun x y =>
  1 ≤ x ∧ x ≤ d ∧ Span a b y ∧ (r ≤ x ∨ y = a ∨ y = b)

theorem horiz {a b y : ℤ} (h : a ≤ b) (C : Area) (p : Bool)
    (hc : ∀ x, a ≤ x → x ≤ b → (p = true ↔ C x y)) :
    Draw C (List.replicate (b-a+1).toNat p) (a,y) (b,y) (Bar a b y) := by
  apply Draw.line (fun i => (a + i, y)) _ (by omega)
  · simp
  · simp only [Prod.mk.injEq]; exact ⟨by omega, trivial⟩
  · intro i hi; simp only [Step]; omega
  · intro i j he; simpa using he
  · intro i hi; simp only [Bar, and_true]; omega
  · exact fun i hi => hc _ (by dsimp; omega) (by dsimp; omega)

theorem vertical {x a b : ℤ} (h : a ≤ b) :
    Draw Blank (Dry (b-a+1).toNat) (x,a) (x,b) (Post x a b) := by
  apply Draw.line (fun i => (x, a + i)) _ (by omega)
  · simp
  · simp only [Prod.mk.injEq]; exact ⟨trivial, by omega⟩
  · intro i hi; simp only [Step]; omega
  · intro i j he; simpa using he
  · intro i hi; simp only [Post, true_and]; omega
  · simp [Blank]

theorem arch {a b d : ℤ} (hab : a ≠ b) (hd : 2 ≤ d) :
    Draw Blank (Dry (2*d + |b-a| - 1).toNat) (1,a) (1,b) (Arc a b d d) := by
  have up (u v : ℤ) (hlt : u < v) :
      Draw Blank (Dry (2*d + (v-u) - 1).toNat) (1,u) (1,v) (Arc u v d d) := by
    have bar (y : ℤ) := horiz (a := 1) (b := d-1) (y := y) (by omega) Blank false (by simp [Blank])
    have z := (bar u).join (vertical (x := d) hlt.le) (by simp only [Step]; omega)
      (by unfold Bar Post; intros; omega)
    have w := z.join (bar v).flip (by simp only [Step]; omega)
      (by unfold Merge Bar Post; intros; omega)
    simp only [Dry, List.reverse_replicate, ← List.replicate_add] at w ⊢
    convert w.widen (S := Arc u v d d) (by unfold Merge Bar Post Arc Span; intros; omega) using 2
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_of_pos (by omega : 0 < b-a)]
    exact up a b h
  · rw [abs_of_neg (by omega : b-a < 0), neg_sub]
    have hr := (up b a h).flip
    rw [Dry, List.reverse_replicate] at hr
    exact hr.widen (by unfold Arc Span; intros; omega)

theorem paddedArch {a b r u : ℤ} (hab : a ≠ b) (hr : 2 ≤ r) (h₁ : 0 ≤ u)
    (h₂ : u < |b - a|) :
    Draw Blank (Dry (2*(r+2) + 2*u + |b-a| - 1).toNat) (1,a) (1,b) (Arc a b r (r+2)) := by
  have up (k l : ℤ) (hlt : k + u < l) :
      Draw Blank (Dry (2*(r+2) + 2*u + (l-k) - 1).toNat) (1,k) (1,l) (Arc k l r (r+2)) := by
    have h := horiz (a := 1) (b := r-1) (y := k) (by omega) Blank false (by simp [Blank])
    have a₁ := h.join (vertical (x := r) (b := k+u) (a := k) (by omega))
      (by simp only [Step]; omega) (by unfold Bar Post; intros; omega)
    have a₂ := a₁.join (vertical (x := r+1) (b := k+u) (a := k) (by omega)).flip
      (by simp only [Step]; omega) (by unfold Merge Bar Post; intros; omega)
    have a₃ := a₂.join (vertical (x := r+2) (b := l) (a := k) (by omega))
      (by simp only [Step]; omega) (by unfold Merge Bar Post; intros; omega)
    have t := horiz (a := 1) (b := r+1) (y := l) (by omega) Blank false (by simp [Blank])
    have path := a₃.join t.flip (by simp only [Step]; omega)
      (by unfold Merge Bar Post; intros; omega)
    simp only [Dry, List.reverse_replicate, ← List.replicate_add] at path ⊢
    convert path.widen (S := Arc k l r (r+2)) (by unfold Merge Bar Post Arc Span; intros; omega)
      using 2
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_of_pos (by omega : 0 < b-a)] at h₂ ⊢
    exact up a b (by omega)
  · rw [abs_of_neg (by omega : b-a < 0), neg_sub] at h₂ ⊢
    have hr' := (up b a (by omega)).flip
    rw [Dry, List.reverse_replicate] at hr'
    exact hr'.widen (by unfold Arc Span; intros; omega)

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
