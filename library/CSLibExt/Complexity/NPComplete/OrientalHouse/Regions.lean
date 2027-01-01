/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orbit

/-!
# Contours of trees of square blocks

Number the corners of a block clockwise from zero at the top left. A side is
named by its first corner. Matching two sides exchanges the destinations of
their clockwise steps. An unmatched side keeps its old step. In a finite
forest all four corners of a block belong to one orbit. A mark on each
root suffices to contract the contours, including all unmarked branches.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

/-- A matching of block sides. Unused sides are fixed points. -/
structure Seams (B : Type) where
  across : B × Fin 4 → B × Fin 4
  invol : Function.Involutive across

namespace Seams

variable {B J : Type} (s : Seams B)

/-- The next corner after crossing the chosen seam, or just turning clockwise. -/
def contour : Perm (B × Fin 4) :=
  (s.invol.toPerm).trans (prodCongr (Equiv.refl B) (finRotate 4))

/-- A parent side for each block and a depth increasing away from it. On a
root block the designated side need not be matched. -/
def Forest : Prop :=
  ∃ (depth : B → ℕ) (parent : B → Fin 4), ∀ b d, d ≠ parent b →
    s.across (b, d) ≠ (b, d) → depth b < depth (s.across (b, d)).1

private lemma three_sides (b : B) (p : Fin 4)
    (step : ∀ d, d ≠ p → s.contour.SameCycle (b, d) (b, d + 1)) :
    ∀ d e, s.contour.SameCycle (b, d) (b, e) := by
  have h₁ := step (p + 1) ((by decide : ∀ a : Fin 4, a + 1 ≠ a) p)
  have h₂ := step (p + 1 + 1) ((by decide : ∀ a : Fin 4, a + 1 + 1 ≠ a) p)
  have h₃ := step (p + 1 + 1 + 1) ((by decide : ∀ a : Fin 4, a + 1 + 1 + 1 ≠ a) p)
  rw [(by decide : ∀ a : Fin 4, a + 1 + 1 + 1 + 1 = a) p] at h₃
  have all (a : Fin 4) : s.contour.SameCycle (b, a) (b, p) := by
    rcases (by decide : ∀ x y : Fin 4, y = x ∨ y = x + 1 ∨ y = x + 1 + 1 ∨
      y = x + 1 + 1 + 1) p a with rfl | rfl | rfl | rfl
    · exact .rfl
    · exact h₁.trans (h₂.trans h₃)
    · exact h₂.trans h₃
    · exact h₃
  exact fun d e => (all d).trans (all e).symm

/-- The four corners of any block in a finite forest belong to one orbit. -/
theorem corners [Finite B] (h : s.Forest) (b : B) (d e : Fin 4) :
    s.contour.SameCycle (b, d) (b, e) := by
  obtain ⟨depth, parent, below⟩ := h
  let rel (a b : B) := depth b < depth a
  have : IsTrans B rel := ⟨fun _ _ _ h₁ h₂ => lt_trans h₂ h₁⟩
  have : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
  induction b using (Finite.wellFounded_of_trans_of_irrefl rel).induction generalizing d e with
  | h b ih =>
    refine s.three_sides b (parent b) ?_ d e
    intro k hk
    have eq (x) : s.contour x = ((s.across x).1, (s.across x).2 + 1) := by
      change ((s.across x).1, finRotate 4 (s.across x).2) = _
      rw [finRotate_apply]
    have next := (SameCycle.refl s.contour (b, k)).apply_right
    rw [eq] at next
    by_cases fix : s.across (b, k) = (b, k)
    · rwa [fix] at next
    have down := below b k hk fix
    have back := (SameCycle.refl s.contour (s.across (b, k))).apply_right
    rw [eq, s.invol _] at back
    exact next.trans ((ih _ down _ _).trans back)

/-- Every block either contains a contact or has a seam leading closer to one. -/
def Rooted (mark : J → B × Fin 4) : Prop :=
  ∃ dist : B → ℕ, ∀ b, (∃ j, (mark j).1 = b) ∨ ∃ d, dist (s.across (b, d)).1 < dist b

/-- A clockwise walk from any corner of a finite rooted forest reaches a first contact. -/
theorem reaches [Finite B] (h : s.Forest) {mark : J → B × Fin 4} (hr : s.Rooted mark)
    (x : B × Fin 4) : ∃ j, Orbit.ToMark s.contour mark j x := by
  obtain ⟨dist, down⟩ := hr
  have reach (y : B × Fin 4) : ∃ j, s.contour.SameCycle y (mark j) := by
    induction y using (measure (fun z : B × Fin 4 => dist z.1)).wf.induction with
    | h y ih =>
      rcases down y.1 with ⟨j, hj⟩ | ⟨d, hd⟩
      · refine ⟨j, ?_⟩
        change s.contour.SameCycle (y.1, y.2) ((mark j).1, (mark j).2)
        rw [hj]
        exact s.corners h _ _ _
      have step := (s.corners h y.1 y.2 d).apply_right
      obtain ⟨j, hj⟩ := ih (s.contour (y.1, d)) hd
      exact ⟨j, step.trans hj⟩
  obtain ⟨j, hj⟩ := reach x
  obtain ⟨n, hn⟩ := hj.exists_nat_pow_eq
  clear hj
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Perm.one_apply] at hn
    exact ⟨j, by rw [hn]; exact .here⟩
  | succ n ih =>
    by_cases hm : ∃ k, x = mark k
    · obtain ⟨k, rfl⟩ := hm
      exact ⟨k, .here⟩
    rw [pow_succ, Perm.mul_apply] at hn
    obtain ⟨k, hk⟩ := ih _ hn
    exact ⟨k, .step (fun a e => hm ⟨a, e⟩) hk⟩

end Seams

namespace Orbit

variable {W J X : Type} {c : Perm W} {mark : J → W} {order : Perm J}

/-- Local certificate for the cyclic order of contacts. A corner carries the
name of the next contact, changing only on the step past a contact. -/
structure OrderLabels (c : Perm W) (mark : J → W) (order : Perm J) where
  label : W → J
  atMark (j) : label (mark j) = j
  past (j) : label (c (mark j)) = order j
  same (x) : (∀ j, x ≠ mark j) → label (c x) = label x

/-- A contact-to-contact walk has the destination given by the labels. -/
theorem OrderLabels.paths (l : OrderLabels c mark order)
    (cover : ∀ x, ∃ j, ToMark c mark j x) (j : J) :
    ToMark c mark (order j) (c (mark j)) := by
  have correct {w k} (h : ToMark c mark k w) : l.label w = k := by
    induction h with
    | here => exact l.atMark _
    | step hn _ ih => exact (l.same _ hn).symm.trans ih
  obtain ⟨k, hk⟩ := cover (c (mark j))
  rwa [(l.past j).symm.trans (correct hk)]

/-- Subdivide each marked edge with a receiving and sending cell. A switch
pairs each receiver with the sender at `turn j`. -/
structure Detours (c : Perm W) (mark : J → W) (turn : Perm J) (f : X → X) where
  white : W → X
  recv : J → X
  send : J → X
  injective : Function.Injective send
  disjoint (j k) : recv j ≠ send k
  separate (x j) : white x ≠ send j
  total (x) : (∃ w, x = white w) ∨ (∃ j, x = recv j) ∨ ∃ j, x = send j
  along (x) : (∀ j, x ≠ mark j) → f (white x) = white (c x)
  enter (j) : f (white (mark j)) = recv j
  pair (j) : f (recv j) = send (turn j)
  leave (j) : f (send j) = white (c (mark j))

/-- Subdivision and switching give a single orbit exactly when the induced
successor on contacts does, provided every white corner reaches a contact. -/
theorem Detours.contract [Finite X] {turn : Perm J} {f : X → X}
    (D : Detours c mark turn f) (l : OrderLabels c mark order)
    (cover : ∀ x, ∃ j, ToMark c mark j x) : OneOrbit f ↔ OneOrbit (turn * order) := by
  have onto : Function.Surjective f := by
    intro x
    rcases D.total x with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨y, rfl⟩ := c.surjective w
      by_cases hy : ∃ j, y = mark j
      · obtain ⟨j, rfl⟩ := hy
        exact ⟨D.send j, D.leave j⟩
      exact ⟨D.white y, D.along y (fun j e => hy ⟨j, e⟩)⟩
    · exact ⟨_, D.enter j⟩
    · obtain ⟨k, rfl⟩ := turn.surjective j
      exact ⟨_, D.pair k⟩
  let g : Perm X := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
  have bridge (j) : ToMark f D.send (turn j) (D.recv j) :=
    .step (D.disjoint j) (by rw [D.pair]; exact .here)
  have lift {w j} (h : ToMark c mark j w) : ToMark f D.send (turn j) (D.white w) := by
    induction h with
    | here => exact .step (D.separate _) (by rw [D.enter]; exact bridge _)
    | step hn _ ih => exact .step (D.separate _) (by rwa [D.along _ hn])
  refine Orbit.contract (f := g) D.injective (turn * order) ?_ ?_
  · intro j
    change ToMark f D.send (turn (order j)) (f (D.send j))
    rw [D.leave]
    exact lift (l.paths cover j)
  intro x
  rcases D.total x with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨k, hk⟩ := cover w
    exact ⟨_, lift hk⟩
  · exact ⟨_, bridge j⟩
  · exact ⟨_, .here⟩

end Orbit

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
