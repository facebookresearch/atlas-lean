/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Layout
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orders
import Mathlib.Tactic.FinCases

/-!
# From a segment graph to a signed rotation system

An end is identified by its lattice point and the side it uses. At most
three of the four sides are occupied. Rotating to the next occupied side
is then a permutation whose cycles of length one, two or three are exactly
the sets of ends at each point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- Advance to the first occupied side strictly clockwise after `d`, returning
to `d` when the other three are vacant. -/
def around (present : Fin 4 → Bool) (d : Fin 4) : Fin 4 :=
  if present (d + 1) then d + 1 else if present (d + 2) then d + 2
  else if present (d + 3) then d + 3 else d

/-- Local properties of the rotation at one lattice point. -/
theorem around_spec (present : Fin 4 → Bool) (gap : ∃ j, present j = false)
    (d : Fin 4) (hd : present d) :
    let t := around present
    present (t d) ∧ (t d = d ∨ t (t d) = d ∨ t (t (t d)) = d) ∧
      ∀ e, present e → e = d ∨ e = t d ∨ e = t (t d) := by
  have check : ∀ a b c f : Bool, ∀ i : Fin 4,
      let m := ![a, b, c, f]
      let t := around m
      (∃ j, m j = false) → m i = true → m (t i) = true ∧
      (t i = i ∨ t (t i) = i ∨ t (t (t i)) = i) ∧
      ∀ e, m e → e = i ∨ e = t i ∨ e = t (t i) := by decide +kernel
  have eq : ![present 0, present 1, present 2, present 3] = present := by
    funext i
    fin_cases i <;> rfl
  have h := check (present 0) (present 1) (present 2) (present 3) d
  rw [eq] at h
  exact h gap hd

/-- A connected drawing of signed segments, with one incident end per
occupied side. The graph uses only points incident with some segment. -/
structure Drawing (E : Type) where
  run : E → Tile.Run
  gate : Point → Bool
  invert : E → Bool
  axial (e) : (run e).axial
  apart (e f) : e ≠ f → (run e).compatible (run f)
  spare (p) : ∃ d : Fin 4, ∀ e, ((run e).a = p → Tile.heading p (run e).b ≠ d.val) ∧
    ((run e).b = p → Tile.heading p (run e).a ≠ d.val)
  connected (a : Point → Prop) : (∀ e, a (run e).a ↔ a (run e).b) →
    ∀ e, a (run e).a → ∀ f, a (run f).a

namespace Drawing

variable {E : Type} (D : Drawing E)

/-- The initial endpoint is `false` and the final endpoint is `true`. -/
def point (x : E × Bool) := if x.2 then (D.run x.1).b else (D.run x.1).a

/-- Side of a segment viewed from a specified end. -/
def side (x : E × Bool) : Fin 4 :=
  ⟨Tile.heading (D.point x) (D.point (x.1, !x.2)), by unfold Tile.heading; split_ifs <;> decide⟩

/-- The mask of occupied sides. -/
noncomputable def mask (p : Point) (d : Fin 4) : Bool := by
  classical
  exact decide (∃ x, D.point x = p ∧ D.side x = d)

theorem mask_iff (p : Point) (d : Fin 4) : D.mask p d = true ↔
    ∃ x, D.point x = p ∧ D.side x = d := by
  simp [mask]

theorem missing (p : Point) : ∃ d, D.mask p d = false := by
  obtain ⟨d, h⟩ := D.spare p
  refine ⟨d, Bool.eq_false_iff.mpr ?_⟩
  rw [ne_eq, mask_iff]
  rintro ⟨⟨e, _ | _⟩, hp, he⟩
  · apply (h e).1 hp
    rw [← hp]
    exact congrArg Fin.val he
  · apply (h e).2 hp
    rw [← hp]
    exact congrArg Fin.val he

/-- The tile immediately beyond a logical endpoint is strictly inside its
scaled segment and is determined by the outward side. -/
theorem neighbor (x : E × Bool) : ∃ k, 0 < k ∧ k < (D.run x.1).pitch ∧
    (D.run x.1).locate k = dilate (D.point x) + Block.delta (D.side x) := by
  obtain ⟨e, b⟩ := x
  have h := D.axial e
  have hl := Tile.Run.long h
  simp [Tile.Run.axial] at h
  refine ⟨if b then (D.run e).pitch - 1 else 1, by cases b <;> dsimp <;> omega,
    by cases b <;> dsimp <;> omega, ?_⟩
  have dir : (D.side (e, b)).val = Tile.heading (D.point (e, b)) (D.point (e, !b)) := rfl
  have delta (d : Fin 4) : Block.delta d = if d.val = 0 then (0, -1) else
      if d.val = 1 then (1, 0) else if d.val = 2 then (0, 1) else (-1, 0) := by
    fin_cases d <;> rfl
  rw [delta, dir]
  cases b <;> simp only [point, Tile.heading, Tile.Run.locate, dilate, Tile.Run.pitch,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> first | contradiction | omega |
      apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem unique {x y : E × Bool} (hp : D.point x = D.point y) (hs : D.side x = D.side y) :
    x = y := by
  have seg : x.1 = y.1 := by
    by_contra ne
    obtain ⟨j, hj, hj', a⟩ := D.neighbor x
    obtain ⟨k, hk, hk', b⟩ := D.neighbor y
    rw [hp, hs] at a
    have := (Tile.Run.meet (D.apart _ _ ne) (D.axial _) (D.axial _) hj'.le hk'.le
      (a.trans b.symm)).1
    omega
  obtain ⟨e, a⟩ := x
  obtain ⟨f, b⟩ := y
  change e = f at seg
  subst f
  have h := D.axial e
  cases a <;> cases b <;> first | rfl | simp [point, Tile.Run.axial, Prod.ext_iff] at hp h; omega

theorem next_end (x : E × Bool) :
    ∃ y, D.point y = D.point x ∧ D.side y = around (D.mask (D.point x)) (D.side x) := by
  apply (D.mask_iff _ _).mp
  exact (around_spec _ (D.missing _) _ ((D.mask_iff _ _).mpr ⟨x, rfl, rfl⟩)).1

/-- The endpoint reached by clockwise rotation at a logical junction. -/
noncomputable def next (x : E × Bool) := (D.next_end x).choose

theorem geometry (x : E × Bool) : D.point (D.next x) = D.point x ∧
    D.side (D.next x) = around (D.mask (D.point x)) (D.side x) := by
  exact (D.next_end x).choose_spec

theorem turns (x : E × Bool) : D.next x = x ∨ D.next (D.next x) = x ∨
    D.next (D.next (D.next x)) = x := by
  have h := (around_spec _ (D.missing _) _ ((D.mask_iff _ _).mpr ⟨x, rfl, rfl⟩)).2.1
  rcases h with h | h | h
  · exact .inl (D.unique (D.geometry x).1 ((D.geometry x).2.trans h))
  · exact .inr (.inl (D.unique (by simp only [(D.geometry _).1])
      (by simp only [(D.geometry _).2, (D.geometry _).1]; exact h)))
  · exact .inr (.inr (D.unique (by simp only [(D.geometry _).1])
      (by simp only [(D.geometry _).2, (D.geometry _).1]; exact h)))

theorem all_ends {x y : E × Bool} (h : D.point x = D.point y) :
    y = x ∨ y = D.next x ∨ y = D.next (D.next x) := by
  have hx := (D.mask_iff _ _).mpr ⟨x, rfl, rfl⟩
  have hy := (D.mask_iff _ _).mpr ⟨y, h.symm, rfl⟩
  rcases (around_spec _ (D.missing _) _ hx).2.2 _ hy with e | e | e
  · exact .inl (D.unique h.symm e)
  · exact .inr (.inl (D.unique (h.symm.trans (D.geometry _).1.symm)
      (e.trans (D.geometry x).2.symm)))
  · exact .inr (.inr (D.unique (by simp only [(D.geometry _).1, h])
      (by simp only [(D.geometry _).2, (D.geometry _).1]; exact e)))

/-- The signed circuit associated to the drawing. -/
noncomputable def circuit : Signed E where
  rot := {
    toFun := D.next
    invFun := D.next ∘ D.next ∘ D.next ∘ D.next ∘ D.next
    left_inv := by intro x; have := D.turns x; simp only [Function.comp_apply]; grind
    right_inv := by intro x; have := D.turns x; simp only [Function.comp_apply]; grind }
  gate x := D.gate (D.point x)
  inv := D.invert
  stay x := congrArg D.gate (D.geometry x).1
  small := D.turns
  connected := by
    intro p step flip
    let q (a : Point) := ∃ x, D.point x = a ∧ p x
    have atPoint (x) : q (D.point x) ↔ p x := by
      refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
      rintro ⟨y, e, h⟩
      rcases D.all_ends e with rfl | rfl | rfl
      · exact h
      · exact step _ h
      · exact step _ (step _ h)
    have along (e) : q (D.run e).a ↔ q (D.run e).b :=
      (atPoint (e, false)).trans ((Iff.intro (flip e false) (flip e true)).trans
        (atPoint (e, true)).symm)
    have start (e b) : q (D.run e).a ↔ p (e, b) := by
      cases b
      · exact atPoint (e, false)
      · exact (along e).trans (atPoint (e, true))
    rintro ⟨e, b⟩ h ⟨f, c⟩
    exact (start f c).mp (D.connected q along e ((start e b).mpr h) f)

end Drawing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
