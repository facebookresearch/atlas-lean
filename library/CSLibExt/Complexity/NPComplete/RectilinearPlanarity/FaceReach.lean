/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CompassCuts
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Rectangularize
import Mathlib.Tactic.FinCases

/-!
# Reaching the exterior in one direction

Suppose a nonempty family of bounded rectangular faces cannot reach
the exterior by crossing westward sides. Each such face has a turn
into an eastward side. Each incident vertex supplies a northward side
or a straight eastward departure. These choices are distinct even
up to reversal, contradicting the bound on incident sides. The
argument works after any rotation of the compass.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager
open scoped Fin.CommRing

variable {V : Finset ℕ} {F : Multiset (List Step)} {l : List Step}
  {a b : Step} {o : List Step} {i : Fin 4}

/-- A step of a face has a preceding side in the same boundary and
does not reverse it. -/
theorem Face.prev (h : Face l) (ha : a ∈ l) :
    (∃ b ∈ l, b.finish = a.start) ∧ a.edge.dir ≠ a.arrive + 2 := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp ha
  have hr : Face (a :: (q ++ p)) := h.rotate
  obtain ⟨x, hx⟩ := hr.cycle
  rw [Trace] at hx
  obtain ⟨rfl, hn, ht⟩ := hx
  refine ⟨?_, hn⟩
  cases he : q ++ p using List.reverseRecOn with
  | nil =>
    rw [he] at ht
    exact ⟨a, by simp, ht⟩
  | append_singleton t b =>
    have hb : b ∈ q ++ p := by simp [he]
    rw [he, trace_append] at ht
    obtain ⟨y, _, hy⟩ := ht
    rw [Trace] at hy
    exact ⟨b, by simp at hb ⊢; grind, hy.2.2⟩

/-- The rotation is the difference of the lifted endpoint headings
when all steps respect the same choice of integer representatives. -/
theorem Trace.lift_rotation (i : Fin 4) {x y : ℕ × Fin 4} (ht : Trace l x y)
    (hm : ∀ b ∈ l, b.edge.dir ≠ b.arrive + 2 →
      b.turn = ((b.edge.dir - i).val : ℤ) - (b.arrive - i).val) :
    rotation l = ((y.2 - i).val : ℤ) - (x.2 - i).val := by
  induction l generalizing x with
  | nil => rw [Trace] at ht; simp [rotation, ht]
  | cons a t ih =>
    rw [Trace] at ht
    obtain ⟨rfl, hd, ht⟩ := ht
    have he : a.turn = ((a.finish.2 - i).val : ℤ) - (a.start.2 - i).val := hm a (by simp) hd
    have hs := ih ht (fun _ h => hm _ (List.mem_cons_of_mem _ h))
    rw [show rotation (a :: t) = a.turn + rotation t by simp [rotation], he, hs]
    omega

/-- Every heading occurs immediately after a left turn on a face
of rotation four with nonnegative turns. -/
theorem Face.left_departure (h : Face l) (hr : rotation l = 4)
    (hn : ∀ b ∈ l, 0 ≤ b.turn) (i : Fin 4) :
    ∃ b ∈ l, b.edge.dir = i ∧ b.turn = 1 := by
  by_contra! he
  obtain ⟨x, hx⟩ := h.cycle
  have h : ∀ i x y : Fin 4, y ≠ x + 2 → 0 ≤ ons_turnPow x y →
      (y = i → ons_turnPow x y ≠ 1) →
        ons_turnPow x y = ((y - i).val : ℤ) - (x - i).val := by decide
  rw [hx.lift_rotation i (fun b hb hd => h _ _ _ hd (hn _ hb) (he _ hb)), sub_self] at hr
  contradiction

namespace Disk

private theorem bounded_turn (ho : ∀ l ∈ F, l ≠ o → rotation l = 4)
    (hl : l ∈ blocked F i o) : l ∈ F ∧ rotation l = 4 := by
  obtain ⟨hm, hn⟩ := mem_blocked.mp hl
  exact ⟨hm, ho _ hm (fun e => hn (e ▸ .refl))⟩

private def Available (F : Multiset (List Step)) (i : Fin 4) (e : Dart) : Prop :=
  e.dir = i + 3 ∨ e.dir = i + 2 ∧ ∃ a ∈ steps F, a.edge = e ∧ a.turn = 0

private theorem offer (h : Disk V F) (hl : l ∈ blocked F i o) (ha : a ∈ l)
    (he : a.edge.dir = i + 3 ∨ a.arrive = i + 1 ∨ (a.edge.dir = i + 2 ∧ a.turn = 0)) :
    ∃ e ∈ touching F (blocked F i o), e.src = a.edge.src ∧ Available F i e := by
  have hm := (mem_blocked.mp hl).1
  have ht {b} (hb : b ∈ l) : b.edge ∈ touching F (blocked F i o) :=
    Finset.mem_filter.mpr ⟨side_of_step hm hb, Or.inl (by rw [h.owner_eq hm hb]; exact hl)⟩
  rcases he with hn | hs | ⟨he, hz⟩
  · exact ⟨a.edge, ht ha, rfl, Or.inl hn⟩
  · obtain ⟨b, hb, hq⟩ := ((h.face _ hm).prev ha).1
    refine ⟨b.edge.rev, h.touching_rev (ht hb), congrArg Prod.fst hq, Or.inl ?_⟩
    change b.finish.2 + 2 = _
    rw [hq, Step.start, hs]
    exact (by decide : ∀ j : Fin 4, j + 1 + 2 = j + 3) _
  exact ⟨a.edge, ht ha, rfl,
    Or.inr ⟨he, a, mem_steps.mpr ⟨_, hm, ha⟩, rfl, hz⟩⟩

private theorem vertex_choice (h : Disk V F) (hr : Rectangular F)
    (ho : ∀ l ∈ F, l ≠ o → rotation l = 4) (hl : l ∈ blocked F i o) (ha : a ∈ l) :
    ∃ e ∈ touching F (blocked F i o), e.src = a.edge.src ∧ Available F i e := by
  have hp {r b} (hm : r ∈ blocked F i o) (hb : b ∈ r)
      (hd : b.arrive = i + 2 ∨ b.edge.dir = i + 2) :
      ∃ e ∈ touching F (blocked F i o), e.src = b.edge.src ∧ Available F i e := by
    obtain ⟨hx, ht⟩ := bounded_turn ho hm
    have he : ∀ i x y : Fin 4, y ≠ x + 2 → 0 ≤ ons_turnPow x y →
        (x = i + 2 ∨ y = i + 2) →
          y = i + 3 ∨ x = i + 1 ∨ y = i + 2 ∧ ons_turnPow x y = 0 := by decide
    exact h.offer hm hb (he _ _ _ ((h.face _ hx).prev hb).2 (hr _ hx ht _ hb) hd)
  obtain ⟨hx, ht⟩ := bounded_turn ho hl
  have hnext {b} (hb : b ∈ l) (hd : b.edge.dir = i) :
      owner F b.edge.rev ∈ blocked F i o :=
    h.blocked_next (side_of_step hx hb) hd (by rwa [h.owner_eq hx hb])
  have hc : ∀ i x y : Fin 4, y ≠ x + 2 → 0 ≤ ons_turnPow x y →
      (y = i + 3 ∨ x = i + 1 ∨ y = i + 2 ∧ ons_turnPow x y = 0) ∨ y = i ∨ x = i := by
    decide
  rcases hc i a.arrive a.edge.dir ((h.face _ hx).prev ha).2 (hr _ hx ht _ ha) with he | he | he
  · exact h.offer hl ha he
  · obtain ⟨hy, b, hb, hq⟩ := owner_spec (h.reverse (side_of_step hx ha))
    obtain ⟨c, hc, hj, -⟩ := (h.face _ hy).next hb
    have hz : c.start = (a.edge.src, i + 2) := by rw [← hj, Step.finish, hq, Dart.rev, he]
    rw [← show c.edge.src = a.edge.src from congrArg Prod.fst hz]
    exact hp (hnext ha he) hc (Or.inl (congrArg Prod.snd hz))
  obtain ⟨b, hb, hq⟩ := ((h.face _ hx).prev ha).1
  obtain ⟨_, c, hc, hj⟩ := owner_spec (h.reverse (side_of_step hx hb))
  have hx' : b.edge.dir = i := (congrArg Prod.snd hq).trans he
  rw [← show c.edge.src = a.edge.src from
    (congrArg Dart.src hj).trans (congrArg Prod.fst hq)]
  exact hp (hnext hb hx') hc (Or.inr (by rw [hj, Dart.rev, hx']))

private theorem vertices (h : Disk V F) (hr : Rectangular F)
    (ho : ∀ l ∈ F, l ≠ o → rotation l = 4) (v : touched F (blocked F i o)) :
    ∃ e ∈ touching F (blocked F i o), e.src = v.val ∧ Available F i e := by
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp v.property
  rw [← he]
  obtain ⟨hm, hx⟩ := Finset.mem_filter.mp hd
  rcases hx with hx | hx
  · obtain ⟨-, a, ha, eq⟩ := owner_spec hm
    rw [← eq]
    exact h.vertex_choice hr ho hx ha
  obtain ⟨hl, a, ha, eq⟩ := owner_spec (h.reverse hm)
  obtain ⟨b, hb, ht, -⟩ := (h.face _ hl).next ha
  rw [← show b.edge.src = d.src from
    (congrArg Prod.fst ht.symm).trans (congrArg Dart.dst eq)]
  exact h.vertex_choice hr ho hx hb

private theorem faces (h : Disk V F) (hr : Rectangular F)
    (ho : ∀ l ∈ F, l ≠ o → rotation l = 4) (l : blocked F i o) :
    ∃ e ∈ touching F (blocked F i o), owner F e = l.val ∧ e.dir = i + 2 ∧ ¬Available F i e := by
  obtain ⟨hl, ht⟩ := bounded_turn ho l.property
  obtain ⟨a, ha, hd, he⟩ := (h.face _ hl).left_departure ht (hr _ hl ht) (i + 2)
  have hm := h.owner_eq hl ha
  refine ⟨_, Finset.mem_filter.mpr ⟨side_of_step hl ha, Or.inl (hm.symm ▸ l.property)⟩,
    hm, hd, ?_⟩
  rintro (hn | ⟨_, b, hb, hq, hz⟩)
  · exact (by decide : ∀ j : Fin 4, j + 2 ≠ j + 3) i (hd.symm.trans hn)
  have eq : b = a := Multiset.inj_on_of_nodup_map h.darts_nodup b hb a
    (mem_steps.mpr ⟨_, hl, ha⟩) hq
  rw [eq, he] at hz
  contradiction

private theorem both_orientations {X : Type} [Fintype X] {B : Finset Dart}
    (hb : ∀ e ∈ B, e.rev ∈ B) (f : X → Dart) (hi : Function.Injective f)
    (hm : ∀ x, f x ∈ B) (hd : ∀ x, (f x).dir = i + 2 ∨ (f x).dir = i + 3) :
    2 * Fintype.card X ≤ B.card := by
  have hd' (x y : X) : (f x).rev ≠ f y := by
    have he : ∀ i u v : Fin 4, (u = i + 2 ∨ u = i + 3) → (v = i + 2 ∨ v = i + 3) →
        u + 2 ≠ v := by decide
    exact fun h => he i _ _ (hd x) (hd y) (congrArg Dart.dir h)
  let g : Bool × X → B := fun p =>
    if p.1 then ⟨(f p.2).rev, hb _ (hm p.2)⟩ else ⟨f p.2, hm p.2⟩
  have hg : Function.Injective g := by
    rintro ⟨b, x⟩ ⟨c, y⟩ h
    have ht := congrArg Subtype.val h
    cases b <;> cases c <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at ht
    · rw [hi ht]
    · exact (hd' _ _ ht.symm).elim
    · exact (hd' _ _ ht).elim
    · have he := congrArg Dart.rev ht
      simp only [Dart.rev_rev] at he
      rw [hi he]
  simpa using Fintype.card_le_of_injective g hg

private theorem payment (h : Disk V F) (hr : Rectangular F)
    (ho : ∀ l ∈ F, l ≠ o → rotation l = 4) (i : Fin 4) :
    2 * ((touched F (blocked F i o)).card + (blocked F i o).card) ≤
      (touching F (blocked F i o)).card := by
  choose f hf hs ha using h.vertices (i := i) hr ho
  choose g hg ht hd hn using h.faces (i := i) hr ho
  have hi : Function.Injective (Sum.elim f g) := by
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (Subtype.ext
        ((hs x).symm.trans ((congrArg Dart.src e).trans (hs y))))
    · change f x = g y at e
      exact (hn y (e ▸ ha x)).elim
    · change g x = f y at e
      exact (hn x (e.symm ▸ ha y)).elim
    · exact congrArg Sum.inr (Subtype.ext
        ((ht x).symm.trans ((congrArg (owner F) e).trans (ht y))))
  have hm : ∀ x, Sum.elim f g x ∈ touching F (blocked F i o) := Sum.rec hf hg
  have hp : ∀ x, (Sum.elim f g x).dir = i + 2 ∨ (Sum.elim f g x).dir = i + 3 := by
    rintro (x | x)
    · exact (ha x).elim Or.inr fun h => Or.inl h.1
    · exact Or.inl (hd x)
  simpa using both_orientations (fun _ => h.touching_rev) _ hi hm hp

/-- In a rectangularized disk, from every face one can reach the
exterior by crossing only sides with the specified heading, from
their left face to their right face. -/
theorem reach (h : Disk V F) (hr : Rectangular F) (ho : o ∈ F) (ht : rotation o = -4)
    (hl : l ∈ F) (i : Fin 4) : Relation.ReflTransGen (Across F i) l o := by
  obtain ⟨r, _, _, hp⟩ := h.outer
  have he : o = r := by
    by_contra hn
    have := hp o ho hn
    omega
  subst r
  by_contra hn
  have hb : (blocked F i o).Nonempty := ⟨l, mem_blocked.mpr ⟨hl, hn⟩⟩
  exact (h.blocked_bound ho hb).not_ge (h.payment hr hp i)

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
