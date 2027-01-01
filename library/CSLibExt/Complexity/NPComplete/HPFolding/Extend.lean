/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Snake
import Mathlib.Tactic

/-!
# Extending a drawing by a visit to a bin
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

def radius (n : ℕ) : ℤ := 3 * n + 3

def reach (d : Data) (t : ℕ) : ℤ := (t : ℤ) * d.width + 1

def Past (d : Data) (t : ℕ) (y h : ℤ) (F : ℤ → Prop) : Area := fun x i =>
  x ≤ edge d + reach d t ∧ (i = y → x ≤ edge d) ∧ (F i → x < -h)

def Filled (d : Data) (s : List Bool) (t : ℕ) (y h : ℤ) (F : ℤ → Prop) :=
  Draw (Cell (edge d)) s (-1,edge d) (edge d,y) (Past d t y h F)

def PieceArea (d : Data) (a b h k : ℤ) (F G : ℤ → Prop) : Area := fun x i =>
  -h ≤ x ∧ x ≤ edge d + 1 ∧ F i ∧ (i = a → x ≤ edge d) ∧ (i = b → x ≤ edge d) ∧
    (G i → x < -k)

variable {d : Data} {s u : List Bool} {t : ℕ} {y h k a b : ℤ} {F G : ℤ → Prop}

theorem rightArch (d : Data) (t : ℕ) (y a : ℤ) (hy : 0 ≤ y ∧ y ≤ edge d) (hy' : y % 2 = 0)
    (ha : 0 ≤ a ∧ a ≤ edge d) (ha' : a % 2 = 1) :
    ∃ r : ℤ, reach d t < r ∧ r ≤ reach d (t+1) ∧
      Draw (Cell (edge d)) (Dry (d.bridge t)) (edge d + 1,y) (edge d + 1,a)
        (fun x i => Arc y a r r (x - edge d) i) := by
  let r := ((t : ℤ) + 1) * d.width - |a-y| / 2
  have he : (2*r + |a-y| - 1).toNat = d.bridge t := by
    unfold r Data.bridge
    have e : ((2 * (t + 1) * d.width : ℕ) : ℤ) = 2 * (((t : ℤ) + 1) * d.width) := by
      push_cast; ring
    have : 0 ≤ ((t : ℤ) + 1) * d.width := by positivity
    rcases le_total y a with h | h
    · rw [abs_of_nonneg (by omega : 0 ≤ a - y)]
      omega
    · rw [abs_of_nonpos (by omega : a-y ≤ 0)]
      omega
  have br : reach d t < r ∧ r ≤ reach d (t+1) := by
    have hw := (dimensions d).minWidth
    unfold edge at hy ha
    simp only [r, reach, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases le_total y a with h | h
    · rw [abs_of_nonneg (by omega : 0 ≤ a-y)]; omega
    · rw [abs_of_nonpos (by omega : a-y ≤ 0)]; omega
  have two : 2 ≤ r := by
    have : 1 ≤ reach d t := by
      unfold reach
      have : 0 ≤ (t : ℤ) * d.width := by positivity
      omega
    omega
  refine ⟨r,br.1,br.2,?_⟩
  rw [← he]
  exact atRight (arch (by omega) two)

theorem Filled.extend (done : Filled d s t y h F) (hy : 0 ≤ y ∧ y ≤ edge d) (hy' : y % 2 = 0)
    (ha : 0 ≤ a ∧ a ≤ edge d) (ha' : a % 2 = 1) (hb : ¬ Span y a b)
    (hh : 0 ≤ h) (hk : k ≤ h) (fa : F a) (sub : ∀ i, G i → F i)
    (quiet : ∀ i, G i → ¬ Span y a i)
    (piece : Draw (Cell (edge d)) u (edge d, a) (edge d, b) (PieceArea d a b h k F G)) :
    Filled d (s ++ (Dry (d.bridge t) ++ u)) (t+1) b k G := by
  obtain ⟨r,hr,hr',arch⟩ := rightArch d t y a hy hy' ha ha'
  have hm : 0 ≤ edge d := hy.1.trans hy.2
  have ht : 1 ≤ reach d t := by
    unfold reach
    have : 0 ≤ (t : ℤ) * d.width := by positivity
    omega
  have pa := arch.join piece (by simp only [Step]; omega) (by
    intro x i hx hx'
    have := hx'.2.2.1
    have : i ≠ y := by
      rintro rfl
      -- No unvisited row contains the end of the preceding visit.
      obtain ⟨f,hf⟩ := done
      have hp := hf.region (s.length-1) (by have := hf.pos; omega)
      rw [hf.dst] at hp
      have bad : edge d < -h := hp.2.2 ‹F i›
      omega
    unfold Arc at hx
    unfold PieceArea at hx'
    omega)
  have combined := Draw.join done pa (by simp only [Step]; omega) (by
    intro x i hx hi
    unfold Past at hx
    rcases hi with harc | hrw
    · have hx' := hx.2.2
      unfold Arc at harc
      rcases harc.2.2.2 with h' | rfl | rfl
      · omega
      · have := hx.2.1 rfl; omega
      · have := hx' fa; omega
    · exact not_lt_of_ge hrw.1 (hx.2.2 hrw.2.2.1))
  apply combined.widen
  intro x i hi
  rcases hi with old | ray | block
  · exact ⟨by have := old.1; omega,
      fun he => by
        subst i
        have hb' : F b := by
          obtain ⟨f,hf⟩ := piece
          have last := hf.region (u.length - 1) (by have := hf.pos; omega)
          rw [hf.dst] at last
          exact last.2.2.1
        have := old.2.2 hb'; omega,
      fun g => by have := old.2.2 (sub i g); omega⟩
  · exact ⟨by have := ray.2.1; omega, fun he => (hb (he ▸ ray.2.2.1)).elim,
      fun g => (quiet i g ray.2.2.1).elim⟩
  · exact ⟨by have := block.2.1; omega, block.2.2.2.2.1, block.2.2.2.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
