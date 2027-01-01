/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Filling

/-!
# Rotating the cap at a chosen hub

During rotation, an increment from threshold two or higher changes at most one spoke
in each direction.
The drawings are already known to be triangulations, so it is enough to bound each
of the two directed edge differences. No assumption about common edges is used.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {G H K : Graph I} {a b : ℕ}

/-- There is a walk in the flip graph of this instance of length at most `k`. -/
def Moves (I : Instance) (G H : Graph I) (k : ℕ) := ∃ p : (flipGraph I).Walk G H, p.length ≤ k

/-- Append two bounded flip walks, by `SimpleGraph.Walk.length_append`. -/
theorem Moves.add (h : Moves I G H a) (h' : Moves I H K b) : Moves I G K (a + b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q,by rw [SimpleGraph.Walk.length_append]; exact Nat.add_le_add hp hq⟩

/-- Reverse a bounded flip walk, by `SimpleGraph.Walk.length_reverse`. -/
theorem Moves.reverse (h : Moves I G H a) : Moves I H G a := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by rwa [SimpleGraph.Walk.length_reverse]⟩

/-- Two triangulations differing by at most one lost and one gained edge are at most
one flip apart, by `flip_of_losses`. -/
theorem Moves.single (hg : IsTriangulation I G) (hh : IsTriangulation I H)
    (h : OneLoss G H) (h' : OneLoss H G) : Moves I G H 1 := by
  by_cases he : G = H
  · subst H; exact ⟨.nil,Nat.zero_le _⟩
  · exact ⟨.cons (flip_of_losses hg hh he h h') .nil,le_rfl⟩

/-- A threshold of `j` on the selected cap and the initial value on the other caps. -/
def threshold (u : Fin n) (j : Pos n) (v : Fin n) := if v = u then j else initial n

namespace Model

variable (M : Model t I) (u : Fin n) (bits : Slot n → Bool) (A : Graph I)

/-- The drawing at threshold `j` on cap `u`, with no hub exposed in the core. -/
def rotate (j : Pos n) := M.draw none (threshold u j) bits A

private theorem loss {i j : Pos n}
    (hd : ∀ a b c d : Pos n, Spoke 0 i.val a b → ¬ Spoke 0 j.val a b →
      Spoke 0 i.val c d → ¬ Spoke 0 j.val c d → a = c ∧ b = d) :
    OneLoss (M.rotate u bits A i) (M.rotate u bits A j) := by
  have diff {x y : Fin I.1} {r : Zone n} (hne : x ≠ y)
      (h : M.piece none (threshold u i) bits r x y) (hn : ¬ (M.rotate u bits A j).Adj x y) :
      ∃ a b : Pos n, Spoke 0 i.val a b ∧ ¬ Spoke 0 j.val a b ∧
        s(x,y) = s(M.atCap u a,M.atCap u b) := by
    have hh : ¬ M.piece none (threshold u j) bits r x y := fun h => hn (.inl (to_bundle hne h))
    cases r with
    | inr e => exact (hh h).elim
    | inl v =>
      by_cases he : v = u
      · subst v
        simp only [piece, start, threshold, reduceCtorEq, ↓reduceIte, Fin.val_zero] at h hh
        obtain ⟨a,b,hs,rfl,rfl⟩ := h
        exact ⟨a,b,hs,fun he => hh ⟨a,b,he,rfl,rfl⟩,rfl⟩
      · simp only [piece, threshold, he, ↓reduceIte] at h hh
        exact (hh h).elim
  have lost (z) (hz : z ∈ (M.rotate u bits A i).edgeSet)
      (hn : z ∉ (M.rotate u bits A j).edgeSet) :
      ∃ a b : Pos n, Spoke 0 i.val a b ∧ ¬ Spoke 0 j.val a b ∧
        z = s(M.atCap u a,M.atCap u b) := by
    induction z using Sym2.inductionOn with
    | _ x y =>
      have he := (M.rotate u bits A i).mem_edgeSet.mp hz
      have hno : ¬ (M.rotate u bits A j).Adj x y := hn
      have hu := he.ne
      rcases he with h | h
      · obtain ⟨r,h|h⟩ := from_bundle h
        · exact diff hu h hno
        · rw [Sym2.eq_swap]
          exact diff hu.symm h (fun h => hno h.symm)
      · exact (hno (.inr h)).elim
  intro z z' hz hn hz' hn'
  obtain ⟨a,b,h₁,h₂,rfl⟩ := lost z hz hn
  obtain ⟨c,d,h₃,h₄,rfl⟩ := lost z' hz' hn'
  obtain ⟨rfl,rfl⟩ := hd a b c d h₁ h₂ h₃ h₄
  rfl

/-- A single threshold increment costs at most one flip when both drawings are
triangulations and the old threshold is at least two. -/
theorem increment {i j : Pos n} (hi : 2 ≤ i.val) (hj : j.val = i.val + 1)
    (h : IsTriangulation I (M.rotate u bits A i)) (h' : IsTriangulation I (M.rotate u bits A j)) :
    Moves I (M.rotate u bits A i) (M.rotate u bits A j) 1 := by
  apply Moves.single h h'
  · apply M.loss
    rw [hj]
    intro a b c d h₁ h₂ h₃ h₄
    have ha := (Spoke.step hi h₁.1 h₁.2.1).1.mp ⟨h₁,h₂⟩
    have hc := (Spoke.step hi h₃.1 h₃.2.1).1.mp ⟨h₃,h₄⟩
    exact ⟨Fin.ext (ha.1.trans hc.1.symm),Fin.ext (ha.2.trans hc.2.symm)⟩
  · apply M.loss
    rw [hj]
    intro a b c d h₁ h₂ h₃ h₄
    have ha := (Spoke.step hi h₁.1 h₁.2.1).2.mp ⟨h₁,h₂⟩
    have hc := (Spoke.step hi h₃.1 h₃.2.1).2.mp ⟨h₃,h₄⟩
    exact ⟨Fin.ext (ha.1.trans hc.1.symm),Fin.ext (ha.2.trans hc.2.symm)⟩

/-- Opening a selected cap costs at most the depth if each intermediate drawing is a
triangulation. -/
theorem open_cap (h : ∀ j, IsTriangulation I (M.rotate u bits A j)) :
    Moves I (M.draw none (fun _ => initial n) bits A)
      (M.rotate u bits A (lastPos n)) (depth n) := by
  let D := M.draw none (fun _ => initial n) bits A
  have run (k : ℕ) (hk : k < depth n) :
      Moves I D (M.rotate u bits A ⟨k+2,by omega⟩) k := by
    induction k with
    | zero =>
      have he : threshold u (initial n) = fun _ => initial n := by funext v; simp [threshold]
      change Moves I D (M.draw none (threshold u (initial n)) bits A) 0
      rw [he]
      exact ⟨.nil,le_rfl⟩
    | succ k ih =>
      exact (ih (by omega)).add (M.increment u bits A (by simp) (by simp) (h _) (h _))
  have hd := depth_pos n
  obtain ⟨p,hp⟩ := run (depth n - 1) (by omega)
  have he : (⟨depth n - 1 + 2,by omega⟩ : Pos n) = lastPos n := by
    apply Fin.ext; simp only [lastPos,Fin.val_last]; omega
  rw [← he]
  exact ⟨p,hp.trans (Nat.sub_le _ _)⟩

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
