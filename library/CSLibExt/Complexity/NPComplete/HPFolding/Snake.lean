/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Arches
import Mathlib.Tactic

/-!
# Parallel rows and consecutive rows joined by pairs of polar residues
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

variable {m a b r e x : ℤ} {n : ℕ}

theorem atLeft (h : Draw Blank (Dry n) (1, a) (1, b) (Arc a b r e)) :
    Draw (Cell m) (Dry n) (-1,a) (-1,b) (fun x y => Arc a b r e (-x) y) := by
  let g (p : Point) : Point := (-p.1,p.2)
  apply h.move (S := fun x y => Arc a b r e (-x) y) g
  · intro p q he; simpa [g, Prod.ext_iff] using he
  · intro p q hs; simp only [Step, g] at *; omega
  · simp [g]
  · intro p he; have := he.1; simp only [g, Blank, Cell, false_iff]; omega

theorem atRight (h : Draw Blank (Dry n) (1, a) (1, b) (Arc a b r e)) :
    Draw (Cell m) (Dry n) (m+1,a) (m+1,b) (fun x y => Arc a b r e (x-m) y) := by
  let g (p : Point) : Point := (m + p.1,p.2)
  apply h.move (S := fun x y => Arc a b r e (x-m) y) g
  · intro p q he; simpa [g, Prod.ext_iff] using he
  · intro p q hs; simp only [Step, g] at *; omega
  · simp [g]
  · intro p he; have := he.1; simp only [g, Blank, Cell, false_iff]; omega

theorem bend (hx : x < 0 ∨ m < x) (h : b = a + 1 ∨ a = b + 1) :
    Draw (Cell m) (Dry 2) (x,a) (x,b) (fun i j => i = x ∧ (j = a ∨ j = b)) := by
  have raw (u v : ℤ) (he : v = u + 1) :
      Draw (Cell m) (Dry 2) (x,u) (x,v) (fun i j => i = x ∧ (j = u ∨ j = v)) := by
    apply Draw.line (fun i => (x, u + i)) _ (by omega)
    · simp
    · simp [he]
    · intro i hi; simp only [Step]; omega
    · intro i j e; simpa using e
    · intro i hi; dsimp only; exact ⟨rfl, by omega⟩
    · intro i hi; unfold Cell; dsimp only; simp only [Bool.false_eq_true, false_iff]; omega
  rcases h with h | h
  · exact raw a b h
  · have t := (raw b a h).flip
    rw [Dry, List.reverse_replicate] at t
    exact t.widen (fun _ _ h => ⟨h.1,h.2.symm⟩)

def edge (d : Data) : ℤ := (d.width : ℤ) - 1

theorem straightRow (d : Data) (h : 0 ≤ a ∧ a ≤ edge d) :
    Draw (Cell (edge d)) (Wet d.width) (0,a) (edge d,a) (Bar 0 (edge d) a) := by
  have t := horiz (a := 0) (b := edge d) (y := a) (h.1.trans h.2) (Cell (edge d)) true
    (fun _ i j => iff_of_true rfl ⟨i,j,h⟩)
  rw [show (edge d - 0 + 1).toNat = d.width by unfold edge; omega] at t
  exact t

def portal (m : ℤ) (k : ℕ) : ℤ := if k % 2 = 0 then -1 else m+1

def finishX (m : ℤ) (k : ℕ) : ℤ := if k % 2 = 0 then 0 else m

def Strip (m y z t : ℤ) : Area := fun i j =>
  -1 ≤ i ∧ i ≤ m+1 ∧ Span y z j ∧ (j = y → i ≠ m+1) ∧ (j = z → i ≠ t)

def strands (d : Data) (n : ℕ) := Wet d.width ++ d.body (List.replicate n 2)

theorem snake (d : Data) (n : ℕ) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ edge d)
    (hb : 0 ≤ b ∧ b ≤ edge d) (hs : b = a + n ∨ a = b + n) :
    Draw (Cell (edge d)) (strands d n) (edge d,a) (finishX (edge d) n,b)
      (Strip (edge d) a b (portal (edge d) n)) := by
  let m := edge d
  have hm : 0 ≤ m := ha.1.trans ha.2
  induction n generalizing a with
  | zero =>
    have eq : b = a := by omega
    subst b
    have r := (straightRow d ha).flip
    rw [Wet, List.reverse_replicate] at r
    rw [strands, List.replicate_zero, show d.body [] = [] from rfl, List.append_nil]
    apply r.widen
    unfold Bar Strip Span portal
    simp only [Nat.zero_mod, ↓reduceIte]
    intros; omega
  | succ n ih =>
    let u := if a < b then a+1 else a-1
    have hu : u = a+1 ∨ a = u+1 := by unfold u; split <;> omega
    have ub : b = u + n ∨ u = b + n := by unfold u; split <;> omega
    have hbound : 0 ≤ u ∧ u ≤ edge d := by unfold u; split <;> omega
    have tail := ih u hbound ub
    let g (p : Point) : Point := (m-p.1,p.2)
    let W : Area := fun i j => -1 ≤ i ∧ i ≤ m+1 ∧ Span u b j ∧
      (j = u → i ≠ -1) ∧ (j = b → i ≠ portal m (n+1))
    have tail' : Draw (Cell m) (strands d n) (0,u) (finishX m (n+1),b) W := by
      have h₁ : g (edge d,u) = (0,u) := by simp [g,m]
      have h₂ : g (finishX (edge d) n,b) = (finishX m (n+1),b) := by
        change (m-finishX m n,b) = _
        unfold finishX; split_ifs <;> simp <;> omega
      rw [← h₁, ← h₂]
      apply tail.move
      · intro p q he; simpa [Prod.ext_iff, g] using he
      · intro p q e; simp only [g, Step] at *; omega
      · intro p h
        change Strip m u b (portal m n) p.1 p.2 at h
        simp only [Strip, W, g, portal, Span] at h ⊢
        split_ifs at h ⊢ <;> omega
      · intro p _; change Cell m p.1 p.2 ↔ Cell m (m-p.1) p.2; unfold Cell; omega
    have line := (straightRow d ha).flip
    rw [Wet, List.reverse_replicate] at line
    have head := line.join (bend (x := -1) (.inl (by omega)) hu) (by simp [Step])
      (by unfold Bar; intros; omega)
    have apart : ¬Span u b a := by unfold u Span; split_ifs <;> omega
    have full := head.join tail' (by simp [Step]) (by
      unfold Merge Bar W
      intro i j h hj
      rcases h with h | h
      · exact apart (h.2.2 ▸ hj.2.2.1)
      · rcases h.2 with rfl | rfl
        · exact apart hj.2.2.1
        · exact hj.2.2.2.1 rfl h.1)
    have he : strands d (n+1) = (List.replicate d.width true ++ Dry 2) ++ strands d n := by
      simp only [strands, Data.body, Wet, Dry, List.replicate_succ, List.flatMap_cons,
        List.append_assoc]
    rw [he]
    apply full.widen
    change ∀ i j, Merge (Merge (Bar 0 m a) _) W i j → Strip m a b (portal m (n + 1)) i j
    unfold Merge Strip W Bar Span portal
    have : a ≠ b := by omega
    unfold u
    intros; split_ifs at * <;> omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
